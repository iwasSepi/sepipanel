"""Regression tests against an isolated copy. No live services or network required."""
import importlib.util
import json
from pathlib import Path
import shutil
import tempfile
import threading
import unittest
from unittest.mock import patch


class OperationTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        file = self.root / "sepipanel.py"
        shutil.copyfile(Path(__file__).resolve().parents[1] / file.name, file)
        spec = importlib.util.spec_from_file_location("isolated_panel", file)
        self.p = p = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(p)
        self.addCleanup(p._db.close)
        p.apply_inbound = lambda *a, **kw: ""
        p.run = lambda *a, **kw: (1, "", "")
        p.XRAY_DIR = str(self.root)
        p.set_setting("panel_path", "ops")
        p.set_setting("public_url", "https://example.org")
        self.web = p.app.test_client()
        with self.web.session_transaction() as s:
            s.update(u=1, v="0", role="super")
        self.ib = p.x("INSERT INTO inbounds(name,port,address4,use_psk,public_key) VALUES('small',34010,'10.44.0.1/30',0,'demo')")

    def api(self, path, data, method="POST"):
        return self.web.open("/ops/api/" + path, method=method, json=data,
                             headers={"X-Requested-With": "sepipanel"})

    def client(self, **opts):
        obj = dict(name="member", inbounds=[self.ib], external_id="order1")
        reply = self.api("v1/clients", {**obj, **opts})
        self.assertIn(reply.status_code, [200, 201], reply.data)
        return reply.get_json()["clients"][0]

    def test_create_group_rollback_and_reuse(self):
        p = self.p
        resp = self.api("v1/clients", dict(name="group", count=2, inbounds=[self.ib]))
        self.assertEqual(resp.status_code, 400)
        self.assertEqual(len(p.q("SELECT * FROM clients")), 0)
        self.assertEqual(len(p.q("SELECT * FROM client_inbound")), 0)
        c = self.client()
        self.assertEqual(self.client()["id"], c["id"])

    def test_invalid_edit_rollback_and_partial_update(self):
        p = self.p
        c = self.client(limit_gb=2, days=4)
        path = "clients/" + str(c["id"])
        resp = self.api(path, dict(name="bad", links=[dict(inbound_id=888)]), "PUT")
        self.assertEqual(resp.status_code, 400)
        self.assertEqual(p.q("SELECT name FROM clients", (), True)[0], c["name"])
        self.assertEqual(self.api(path, dict(name="next"), "PUT").status_code, 200)
        updated = self.client()
        for k in ("token", "expiry", "limit_bytes", "links"):
            self.assertEqual(updated[k], c[k], k)
        self.assertEqual(updated["name"], "next")

    def test_settings_reject_partial_save(self):
        p = self.p
        resp = self.api("settings", dict(public_url="https://incorrect.example", update_interval=-1), "PUT")
        self.assertEqual(resp.status_code, 400)
        self.assertEqual(p.setting("public_url"), "https://example.org")

    def test_invalid_values(self):
        for data in ([1], dict(name="x", limit_gb="nan"), dict(name="x", limit_gb=-3),
                     dict(name="x", limit_gb="1e80"), dict(name="x", expiry=10**25),
                     dict(name="x", links=[2]), dict(name="x", count=1.5)):
            with self.subTest(data=data):
                self.assertEqual(self.api("clients", data).status_code, 400)

    def test_all_protocol_traffic_accounting(self):
        p = self.p
        aid = p.x("INSERT INTO admins(username,pass_hash) VALUES('seller','unused')")
        kid = p.x("INSERT INTO api_keys(name,limit_bytes) VALUES('key',60)")
        cid = p.x("INSERT INTO clients(name,token,owner_id,key_id,public_key) VALUES('x','x',?,?,'pub')",(aid,kid))
        for proto in ("vless","ss","trojan","ovpn","l2tp","wg","awg"):
            iid = p.x("INSERT INTO inbounds(name,proto,port,address4,obf) VALUES(?,?,1234,'10.0.0.1/24',?)",
                      (proto,"wg" if proto=="awg" else proto, "{}" if proto=="awg" else ""))
            p.x("INSERT INTO client_inbound(client_id,inbound_id,ovpn_cn,l2tp_user) VALUES(?,?,?,?)",
                (cid,iid,"cert" if proto=="ovpn" else "","ppp" if proto=="l2tp" else ""))
            if proto in ("vless","ss","trojan"):
                p._vless_ingest(dict(id=iid),json.dumps(dict(stat=[
                    dict(name=f"user>>>{cid}-{iid}@sp>>>traffic>>>uplink",value="10")])))
        p.ovpn_status = lambda ib: {"cert": ("ip", 3, 7)}
        p.ppp_sessions = lambda: {"ppp":"ppp1"}
        p._read = lambda path: "a\nb\nppp1: 5 0 0 0 0 0 0 0 5\n"
        p.run = lambda *a, **kw: (0,"server\npub\t-\t(none)\t0\t1\t4\t6\t0\n","")
        p.collect_vless_stats = lambda: None
        p.collect_stats()
        p.collect_stats()
        for table, expr in (("clients","up_bytes+down_bytes"), ("admins","used_bytes"), ("api_keys","used_bytes")):
            self.assertEqual(p.q(f"SELECT {expr} FROM {table}", (), True)[0], 70, table)
        self.assertEqual(self.web.get("/sub/x").status_code, 403)

    def test_missing_openvpn_sample_does_not_rebill(self):
        p = self.p
        cid = self.client()["id"]
        p.x("UPDATE inbounds SET proto='ovpn'")
        p.x("UPDATE client_inbound SET ovpn_cn='demo', last_rx=200")
        p.OVPN_RUN = str(self.root)
        p.collect_ovpn_stats()
        p.ovpn_status = lambda ib: dict(demo=("peer",250,0))
        p.collect_ovpn_stats()
        self.assertEqual(p.q("SELECT up_bytes FROM clients WHERE id=?",(cid,),True)[0],50)

    def test_invalid_xray_keeps_known_good_file(self):
        p = self.p
        old = self.root/"demo.json"
        old.write_text('{"known":"good"}')
        p.ensure_xray = lambda: ""
        p.xray_build = lambda ib: {"invalid":True}
        p.xray_bin = lambda: "xray"
        self.assertTrue(p.apply_vless(dict(name="demo",enabled=1,node_id=0,xcfg="{}")))
        self.assertEqual(old.read_text(),'{"known":"good"}')
        self.assertEqual(list(self.root.glob("*.json")), [old])

    def test_stale_and_expired_subscriptions(self):
        c = self.client()
        path = "/sub/" + c["token"]
        self.assertEqual(self.web.get(path).status_code,200)
        self.assertEqual(self.api("clients/%s/reset-token" % c["id"],{}).status_code,200)
        self.assertEqual(self.web.get(path).status_code,404)
        self.p.x("UPDATE clients SET expiry=1")
        path = "/sub/" + self.client()["token"]
        for suffix in ("", "?format=raw","?format=conf","?format=json","/custom","/custom?format=flat"):
            self.assertEqual(self.web.get(path+suffix).status_code,403)
        self.assertEqual(self.web.get(path+"?format=html").status_code,200)

    def test_state_reads_are_batched(self):
        p = self.p
        p._db.executemany("INSERT INTO clients(name,token) VALUES('demo',?)", [(str(i),) for i in range(150)])
        queries = []
        p._db.set_trace_callback(queries.append)
        res = self.web.get("/ops/api/state")
        p._db.set_trace_callback(None)
        self.assertEqual(res.status_code,200)
        self.assertEqual(len(res.get_json()["clients"]),150)
        self.assertLess(len(queries),90)


    def test_slow_probe_coalesces(self):
        p = self.p
        started, release = threading.Event(), threading.Event()
        def slow():
            started.set()
            release.wait(5)
            return {"small"}
        with patch.object(p, "_read_up_ifaces", side_effect=slow) as read:
            first = threading.Thread(target=p.up_ifaces)
            first.start()
            try:
                self.assertTrue(started.wait(2))
                self.assertEqual(self.web.get("/ops/api/state").status_code,200)
                self.assertEqual(self.web.get("/sub/diagnostic-no-user").status_code,404)
                self.assertEqual(read.call_count,1)
            finally:
                release.set()
                first.join(2)
            self.assertTrue(p._PROBE_LOCK.acquire(timeout=2))
            p._PROBE_LOCK.release()
            self.assertIn("small",p.up_ifaces())

    def test_one_inbound_failure_does_not_stop_restart(self):
        p = self.p
        p.x("INSERT INTO inbounds(name,port,address4) VALUES('next',34011,'10.50.1.1/24')")
        with patch.object(p, "apply_inbound", side_effect=[RuntimeError("fixture"), ""]) as run:
            with self.assertLogs(p.log, "ERROR"):
                p.reconcile()
            self.assertEqual(run.call_count,2)

    def test_concurrent_renew_and_idempotent_order(self):
        from concurrent.futures import ThreadPoolExecutor
        def api(path, data):
            with self.p.app.test_client() as web:
                with web.session_transaction() as session:
                    session.update(u=1,v="0",role="super")
                res = web.post("/ops/api/v1/clients" + path, json=data,headers={"X-Requested-With":"sepipanel"})
                self.assertIn(res.status_code,[200,201],res.data)
                return res.get_json()
        with ThreadPoolExecutor(max_workers=5) as executor:
            payload = dict(inbounds=[self.ib], name="same", external_id="order",limit_gb=1)
            results = list(executor.map(lambda _:api("",payload),range(8)))
            self.assertEqual(sum(not r["existing"] for r in results),1)
            cid = results[0]["clients"][0]["id"]
            list(executor.map(lambda _:api(f"/{cid}/renew",dict(add_gb=1)), range(10)))
        self.assertEqual(self.p.q("SELECT limit_bytes FROM clients",(),True)[0],11*1024**3)

    def test_api_and_account_states(self):
        p = self.p
        key = self.api("apikeys",dict(name="bot")).get_json()["key"]
        headers = dict(Authorization="Bearer "+key)
        web = p.app.test_client()
        path = "/ops/api/v1/clients"
        r = web.post(path,headers=headers,json=dict(name="sample",days=1,inbounds=[self.ib]))
        self.assertEqual(r.status_code,201)
        c = r.get_json()["clients"][0]
        sub = "/sub/"+c["token"]
        self.assertEqual(web.get(sub).status_code,200)
        self.assertEqual(web.get("/ops/api/state",headers=headers).status_code,403)
        p.x("UPDATE api_keys SET limit_bytes=100, used_bytes=100")
        self.assertEqual(web.get(sub).status_code,403)
        p.x("UPDATE api_keys SET used_bytes=0")
        p.x("UPDATE clients SET expiry=1")
        p.collect_stats()
        self.assertEqual(web.get(sub).status_code,403)
        self.assertEqual(web.post(path+f"/{c['id']}/renew",headers=headers,json=dict(add_days=1)).status_code,200)
        self.assertEqual(web.get(sub).status_code,200)
        self.assertEqual(web.get(sub).headers["Cache-Control"],"no-store")

    def test_all_protocol_subscriptions(self):
        import subprocess
        p = self.p
        def local(cmd, *a, **kw):
            if cmd[0] != "openssl":
                return 1, "", ""
            r = subprocess.run(cmd, text=True, capture_output=True, timeout=10)
            return r.returncode, r.stdout, r.stderr
        p.run = local
        p.detect_iface = lambda: "eth0"
        ids = []
        for idx, proto in enumerate(("wg","awg","ovpn","l2tp","vless","ss","trojan")):
            data = dict(name=proto, proto="wg" if proto=="awg" else proto, port=34100+idx,
                        address4=f"10.80.{idx}.1/24", endpoint="vpn.example.org",
                        obf_enabled=proto=="awg", xcfg=dict(security="none",transport="ws"))
            response = self.api("inbounds",data)
            self.assertEqual(response.status_code,200,(proto,response.data))
            ids.append(response.get_json()["id"])
        c = self.client(inbounds=ids)
        url = "/sub/"+c["token"]
        for suffix in ("?format=html","?format=json","?format=conf","?format=raw","","/link.svg"):
            if suffix.endswith(".svg") and not p.qrcode:
                continue
            response = self.web.get(url+suffix)
            self.assertEqual(response.status_code,200,(suffix,response.data[:160]))
        payload = self.web.get(url+"?format=json").get_json()
        self.assertEqual(len(payload),7)
        self.assertTrue(payload[1]["awg"])
        self.assertIn("<cert>",payload[2]["conf"])
        self.assertTrue(payload[3]["l2tp"]["password"])
        raw = self.web.get(url+"?format=raw").get_data(as_text=True)
        self.assertEqual({s.split(":")[0] for s in raw.splitlines()},{"wireguard","vless","trojan","ss"})
        with patch.object(p, "ovpn_sign", side_effect=p.Err("sign error")):
            response = self.api(f"clients/{c['id']}/regen-keys",{})
            self.assertEqual(response.status_code,400)
        self.assertEqual(raw,self.web.get(url+"?format=raw").get_data(as_text=True))
        self.assertEqual(self.api(f"clients/{c['id']}/regen-keys",{}).status_code,200)
        self.assertNotEqual(raw,self.web.get(url+"?format=raw").get_data(as_text=True))
        self.assertEqual(self.p.q("PRAGMA integrity_check",(),True)[0],"ok")
        self.assertFalse(self.p.q("PRAGMA foreign_key_check"))


    def test_local_edit_preflight(self):
        p = self.p
        data = dict(name="one",proto="vless",port=44111,xcfg=dict(security="none"))
        iid = self.api("inbounds",data).get_json()["id"]
        p.xray_bin = lambda: "xray"
        with patch.object(p, "teardown", return_value=None) as stop:
            data["port"] = 44112
            r = self.api(f"inbounds/{iid}",data,"PUT")
            self.assertEqual(r.status_code,400)
            stop.assert_not_called()
            self.assertEqual(p.q("SELECT port FROM inbounds WHERE id=?",(iid,),True)[0],44111)
            p.run = lambda *args,**kw:(0,"","")
            self.assertEqual(self.api(f"inbounds/{iid}",data,"PUT").status_code,200)
            stop.assert_called_once()
            self.assertEqual(p.q("SELECT port FROM inbounds WHERE id=?",(iid,),True)[0],44112)

    def test_port_conflicts(self):
        p = self.p
        p.x("UPDATE inbounds SET port=4500")
        r = self.api("inbounds",dict(name="vpn", proto="l2tp", address4="10.45.0.1/24"))
        self.assertEqual(r.status_code,400)
        r = self.api("inbounds",dict(name="test", proto="ovpn", address4="10.45.0.1/24",
                                    port=p.PANEL_PORT, ovpn=dict(transport="tcp")))
        self.assertEqual(r.status_code,400)

    def test_counter_expiration_and_source_errors(self):
        p = self.p
        p.FAILS.update(old=(1,p.now()-600), active=(1,p.now()))
        p.KEYFAILS["old"] = (1,p.now()-301)
        p._prune_attempts()
        self.assertFalse(p.KEYFAILS)
        self.assertEqual(list(p.FAILS),["active"])
        self.client()
        p.x("UPDATE clients SET expiry=1")
        def unavailable():
            raise RuntimeError("fixture")
        p.collect_ovpn_stats = unavailable
        with self.assertLogs(p.log,"ERROR"):
            p.collect_stats()
        self.assertEqual(p.q("SELECT reason FROM clients",(),True)[0],"expired")

    def test_shell_restore_validates_and_rolls_back(self):
        import os
        import sqlite3
        import subprocess
        p = self.p
        script = (Path(__file__).resolve().parents[1]/"sepipanel.sh").read_text()
        funcs = script[script.index("restore_db()"):script.index("enable_bbr()")]
        funcs = funcs.replace("/root/sepipanel-backups",str(self.root/"backups"))
        test = """set -u
DIR="$PWD"
SVC=fixture
ask(){ echo "$FILE"; }
ok(){ echo "$1"; }
err(){ echo "$1"; }
sleep(){ :; }
systemctl(){ echo "$1" >> calls; if [ "$1" = is-active ] && [ "$FAIL" = 1 ]; then return 1; fi; }
""" + funcs + "\nrestore_db\n"
        p.set_setting("fixture","previous")
        backup = self.root/"backup.db"
        with sqlite3.connect(str(backup)) as copy:
            p._db.backup(copy)
        copy.close()
        p.set_setting("fixture","current")
        p._db.close()
        def restore(path, fail=False):
            return subprocess.run(["bash","-c",test],capture_output=True,text=True,cwd=self.root,
                                  env={**os.environ,"FILE":str(path),"FAIL":str(int(fail))},timeout=10)
        def saved():
            with sqlite3.connect(p.DB_PATH) as db:
                value = db.execute("SELECT v FROM settings WHERE k='fixture'").fetchone()[0]
            db.close()
            return value
        broken = self.root/"bad.db"
        broken.write_bytes(b"not a database")
        self.assertNotEqual(restore(broken).returncode,0)
        self.assertFalse((self.root/"calls").exists())
        self.assertEqual(saved(),"current")
        self.assertNotEqual(restore(backup,True).returncode,0)
        self.assertEqual(saved(),"current")
        result = restore(backup)
        self.assertEqual(result.returncode,0,result.stderr)
        self.assertEqual(saved(),"previous")
        self.assertTrue(Path(p.DB_PATH+".before-restore").exists())


    def test_node_and_tunnel_validation(self):
        p = self.p
        node = p.node_parse(dict(name="test", address="node.example", country="de"))
        self.assertEqual(node["country"],"DE")
        nid = p.x("INSERT INTO nodes(name,address) VALUES('test','node.example')")
        args = dict(name="demo", iran="local", kharej="node:"+str(nid), ports="8000-8002,9000")
        plan = p.bp_parse_new(args)
        self.assertEqual(plan["ports"],["8000-8002","9000"])
        for invalid in ("9001-8999", "65536", "9000=127.0.0.1:70000"):
            with self.assertRaises(p.Err):
                p.bp_parse_new(dict(args, ports=invalid))
        with self.assertRaises(p.Err):
            p.node_parse(dict(name="test2",address="node.example"))
        self.assertEqual(p.parse_bridges("Bridge 192.0.2.1:443"),["192.0.2.1:443"])
        for invalid in ("192.0.2.1:99999", "300.0.2.1:443"):
            with self.assertRaises(p.Err):
                p.parse_bridges(invalid)

    def test_seller_update_keeps_exact_quota_and_expiry(self):
        p = self.p
        aid = p.x("INSERT INTO admins(username,pass_hash,limit_bytes,expiry) VALUES('seller','unused',1234567,2100000000)")
        response = self.api(f"admins/{aid}",{"name":"new"},"PUT")
        self.assertEqual(response.status_code,200)
        row = p.q("SELECT name,limit_bytes,expiry FROM admins WHERE id=?",(aid,),True)
        self.assertEqual(tuple(row),("new",1234567,2100000000))

    def test_custom_subscription_visibility(self):
        p = self.p
        args = dict(name="test",proto="ss",port=44502,xcfg=dict(custom_sub=1))
        iid = self.api("inbounds",args).get_json()["id"]
        c = self.client(inbounds=[iid])
        self.assertTrue(c["custom_sub_flat_url"])
        for field, value in (("enabled",0),("exclude_sub",1)):
            with self.subTest(field=field):
                p.x("UPDATE inbounds SET "+field+"=? WHERE id=?",(value,iid))
                fetched = self.web.get("/ops/api/state").get_json()["clients"][0]
                self.assertFalse(fetched["custom_sub_url"])
                self.assertFalse(fetched["custom_sub_flat_url"])
                p.x("UPDATE inbounds SET enabled=1,exclude_sub=0 WHERE id=?",(iid,))


    def test_subscription_isolates_broken_entries(self):
        p = self.p
        c = self.client()
        bad = p.x("INSERT INTO inbounds(name,proto,port,address4,public_key) VALUES('broken','wg',35555,'10.9.0.1/24',NULL)")
        p.x("INSERT INTO client_inbound(client_id,inbound_id,ip4) VALUES(?,?,'10.9.0.2')",(c["id"],bad))
        url = "/sub/" + c["token"]
        for fmt in ("raw", "conf", "json", "html", ""):
            with self.subTest(fmt=fmt):
                r = self.web.get(url+"?format="+fmt)
                self.assertEqual(r.status_code,200)
                self.assertEqual(r.headers["X-Sepi-Skipped"],"1")
                self.assertNotIn(b"broken",r.data)
        self.assertEqual(len(self.web.get(url+"?format=json").get_json()),1)
        self.assertEqual(self.web.get(url+f"/{bad}.conf").status_code,503)
        self.assertEqual(self.web.get(url+f"?inbound={bad}").status_code,503)
        p.x("UPDATE clients SET enabled=0")
        self.assertEqual(self.web.get(url).status_code,403)

    def test_custom_link_fault_isolation(self):
        p = self.p
        ids = [self.api("inbounds",dict(name="ss"+str(i),port=36000+i,proto="ss",
                                        xcfg=dict(custom_sub=1))).get_json()["id"] for i in range(2)]
        c = self.client(inbounds=ids)
        p.x("UPDATE client_inbound SET vuuid='' WHERE inbound_id=?",(ids[0],))
        for end in ("/custom","/custom?format=flat"):
            r = self.web.get("/sub/"+c["token"]+end)
            self.assertEqual(r.status_code,200)
            self.assertEqual(len(r.get_json()),1)
            self.assertEqual(r.headers["X-Sepi-Skipped"],"1")

    def test_internal_ports_are_reserved_per_node(self):
        p = self.p
        data = dict(name="first",proto="vless",port=34531,xcfg=dict(security="none"))
        iid = self.api("inbounds",data).get_json()["id"]
        port = p.xray_api_port({"id":iid})
        self.assertEqual(self.api("inbounds",dict(data,name="same",port=port)).status_code,400)
        self.assertEqual(self.api("panel",dict(port=port),"PUT").status_code,400)
        nid = p.x("INSERT INTO nodes(name,address) VALUES('remote','node.example')")
        self.assertEqual(self.api("inbounds",dict(data,name="other",port=port,node_id=nid)).status_code,200)
        self.assertEqual(p.xray_api_port({"id":iid}),port)
        p.x("DELETE FROM inbounds WHERE id=?",(iid,))
        self.assertNotIn(port,p._api_ports(0))

    def test_offline_clients_and_inbounds(self):
        p = self.p
        self.client()
        p.x("UPDATE client_inbound SET last_hs=?", (p.now(),))
        def online():
            return self.web.get("/ops/api/state").get_json()["clients"][0]["online"]
        self.assertTrue(online())
        for sql in ("UPDATE clients SET enabled=0","UPDATE clients SET expiry=1","UPDATE inbounds SET enabled=0"):
            p.x("UPDATE clients SET enabled=1,expiry=0")
            p.x(sql)
            self.assertFalse(online())
            self.assertEqual(p.online_ids(),set())

    def test_failed_edit_restores_keys_and_port(self):
        p = self.p
        self.client()
        key = p.gen_psk()
        p.x("UPDATE inbounds SET use_psk=1,private_key=?",(p.gen_private(),))
        p.x("UPDATE client_inbound SET psk=?",(key,))
        snapshot = tuple(p.q("SELECT * FROM inbounds",(),True))
        with patch.object(p,"teardown",return_value=None), patch.object(p,"apply_inbound",side_effect=["failed",""]) as apply:
            r = self.api(f"inbounds/{self.ib}",dict(name="new",port=35560,address4="10.44.0.1/30",use_psk=False),"PUT")
        self.assertEqual(r.status_code,409,r.data)
        self.assertTrue(r.get_json()["restored"])
        self.assertEqual(apply.call_count,2)
        self.assertEqual(tuple(p.q("SELECT * FROM inbounds",(),True)),snapshot)
        self.assertEqual(p.q("SELECT psk FROM client_inbound",(),True)[0],key)
        with patch.object(p,"apply_inbound",return_value="fail"):
            r = self.api(f"inbounds/{self.ib}/toggle",{})
        self.assertEqual(r.status_code,503)
        self.assertFalse(r.get_json()["restored"])
        self.assertEqual(p.q("SELECT enabled FROM inbounds",(),True)[0],1)

    def test_watchdog_honors_stop_and_restart_budget(self):
        p = self.p
        calls = []
        state = ["inactive"]
        def fake(cmd,**kw):
            if cmd[1]=="is-active":
                return 0,state[0],""
            calls.append(cmd)
            return 0,"",""
        p.run = fake
        p._loopback_healthy = lambda:False
        for _ in range(4):
            p.watch_cycle()
        self.assertFalse(calls)
        state[0] = "active"
        for _ in range(6):
            p.watch_cycle()
        self.assertEqual(calls,[["systemctl","try-restart","sepipanel.service"]])
        self.assertEqual(p.q("SELECT COUNT(*) FROM panel_events WHERE code='down'",(),True)[0],1)
        p._loopback_healthy = lambda:True
        p.watch_cycle()
        self.assertTrue(p.q("SELECT * FROM panel_events WHERE code='up'"))
        self.assertTrue(p._can_repair("budget",0))
        self.assertFalse(p._can_repair("budget",30))
        self.assertTrue(p._can_repair("budget",300))
        self.assertTrue(p._can_repair("budget",600))
        self.assertFalse(p._can_repair("budget",1000))
        self.assertTrue(p._can_repair("budget",3610))

    def test_monitor_api_telegram_and_redaction(self):
        p = self.p
        self.assertEqual(p.app.test_client().get("/ops/api/monitor").status_code,401)
        cfg = dict(token="123456:"+"a"*35,chat="-100012345678",automatic=False,telegram=True)
        blocked = self.web.put("/ops/api/monitor",json=cfg,headers={"X-Requested-With":"sepipanel"},
                               environ_overrides={"REMOTE_ADDR":"192.0.2.3"})
        self.assertEqual(blocked.status_code,400)
        self.assertFalse(Path(p._NOTIFY_FILE).exists())
        r = self.api("monitor",cfg,"PUT")
        self.assertEqual(r.status_code,200)
        self.assertEqual(Path(p._NOTIFY_FILE).stat().st_mode & 0o777,0o600)
        p._incident("node",7,False)
        p._incident("node",7,False)
        p._incident("node",7,True)
        with patch.object(p,"_send_telegram",return_value=True) as send:
            p._flush_alerts()
            p._flush_alerts()
            send.assert_called_once()
            self.assertEqual(self.api("monitor/test",{}).status_code,200)
        logs = self.web.get("/ops/api/monitor")
        self.assertEqual(len(logs.get_json()["events"]),2)
        for payload in (r.data,logs.data,Path(p.DB_PATH).read_bytes()):
            self.assertNotIn(cfg["token"].encode(),payload)
            self.assertNotIn(cfg["chat"].encode(),payload)
        self.assertEqual(self.api("monitor",dict(automatic=True,telegram=False),"PUT").status_code,200)
        self.assertFalse(Path(p._NOTIFY_FILE).exists())

    def test_recovery_only_for_enabled_and_confirmed_failed(self):
        p = self.p
        p.iface_up = lambda ib:False
        with patch.object(p,"apply_inbound",return_value="") as apply:
            p.monitor_cycle()
            apply.assert_not_called()
            p.monitor_cycle()
            p.monitor_cycle()
            apply.assert_called_once_with(self.ib,restart=True)
            p.x("UPDATE inbounds SET enabled=0")
            p._REPAIR_TIMES.clear()
            p.monitor_cycle()
            p.monitor_cycle()
            self.assertEqual(apply.call_count,1)

    def test_check_and_partial_result(self):
        p = self.p
        p.iface_up = lambda ib:True
        p.run = lambda cmd,**kw:(0,"34010\n","")
        r = self.api(f"inbounds/{self.ib}/check",{})
        self.assertTrue(r.get_json()["healthy"])
        with patch.object(p,"apply_inbound",return_value="service failure"):
            r = self.api("v1/clients",dict(name="partial",inbounds=[self.ib],external_id="partial"))
        self.assertEqual(r.status_code,202)
        self.assertFalse(r.get_json()["ok"])
        self.assertTrue(r.get_json()["partial"])
        self.assertEqual(len(r.get_json()["clients"]),1)

    def test_missing_tls_never_starts_http(self):
        p = self.p
        p.set_setting("tls_cert",str(self.root/"missing"))
        p.set_setting("tls_key",str(self.root/"missing-key"))
        with patch.object(p,"PanelServer") as server, patch.object(p.sys,"argv",["sepipanel.py"]):
            with self.assertRaisesRegex(SystemExit,"Refusing"):
                p.main()
            server.assert_not_called()


    def test_invalid_json_shape_does_not_break_other_links(self):
        p = self.p
        c = self.client()
        bad = p.x("INSERT INTO inbounds(name,proto,port,xcfg,address4) VALUES('broken','vless',35555,'[]','')")
        p.x("INSERT INTO client_inbound(client_id,inbound_id,vuuid,ip4) VALUES(?,?,'sample','')",(c["id"],bad))
        url = "/sub/" + c["token"]
        for fmt in ("raw","json","html"):
            r = self.web.get(url+"?format="+fmt)
            self.assertEqual(r.status_code,200)
            self.assertEqual(r.headers["X-Sepi-Skipped"],"1")
            self.assertNotIn(b"broken",r.data)
        self.assertEqual(self.web.get(url+"?format=raw&inbound="+str(bad)).status_code,503)

    def test_failed_remote_stop_is_reported(self):
        p = self.p
        nid = p.x("INSERT INTO nodes(name,address) VALUES('remote','node.example')")
        p.x("UPDATE inbounds SET node_id=?,proto='vless',enabled=0",(nid,))
        ib = p.q("SELECT * FROM inbounds",(),True)
        with patch.object(p,"node_call",return_value=(1,"","")):
            self.assertTrue(p.apply_vless_remote(ib))
            self.assertIn(self.ib,p.NODE_DIRTY)
        with patch.object(p,"node_call",return_value=(0,"","")):
            self.assertFalse(p.apply_vless_remote(ib))
            self.assertNotIn(self.ib,p.NODE_DIRTY)

    def test_watchdog_uses_live_http_and_tls_ports(self):
        p = self.p
        p.set_setting("panel_port",1)
        p.set_setting("allowed_ips","192.0.2.1")
        from threading import Thread
        import subprocess
        cert, key = str(self.root/"cert.pem"), str(self.root/"key.pem")
        subprocess.run(["openssl","req","-x509","-newkey","rsa:2048","-nodes","-keyout",key,
                        "-out",cert,"-days","1","-subj","/CN=localhost"],check=True,capture_output=True)
        for tls in [None,(cert,key)]:
            with p.PanelServer("127.0.0.1",0,p.app,tls) as server:
                Thread(target=server.serve_forever,args=(.02,),daemon=True).start()
                try:
                    p.set_setting("watch_live",p.json.dumps(dict(port=server.server_address[1],tls=bool(tls))))
                    self.assertTrue(p._loopback_healthy())
                finally:
                    server.shutdown()
            self.assertFalse(p._loopback_healthy())


    def mt_inbound(self, name="tg", port=34231, **options):
        res = self.api("inbounds",dict(proto="mtproto",name=name,port=port,mt=options,
                                        endpoint="proxy.example.org",endpoint_port=443))
        self.assertEqual(res.status_code,200,res.data)
        return self.p.q("SELECT * FROM inbounds WHERE id=?",(res.get_json()["id"],),True)

    def test_mt_public_secrets_and_access(self):
        p = self.p
        ib = self.mt_inbound(access="shared",mode="tls",domain="chat.example.net")
        iid,key = ib["id"],ib["private_key"]
        url = f"/ops/api/inbounds/{iid}/telegram"
        self.assertEqual(p.app.test_client().get(url).status_code,401)
        with patch.object(p,"mt_metrics",return_value={"shared":{"connects_curr":3}}):
            result = self.web.get(url).get_json()
        self.assertEqual(result["connections"],3)
        self.assertEqual(result["link"],"https://t.me/proxy?server=proxy.example.org&port=443&secret=ee"+key+"chat.example.net".encode().hex())
        self.assertNotIn(key,json.dumps(p.ser_inbound(ib,set())))
        self.assertNotIn(key,self.web.get(f"/ops/api/inbounds/{iid}/conf").get_data(as_text=True))
        self.assertNotIn(iid,[i["id"] for i in self.web.get("/ops/api/v1/inbounds").get_json()["inbounds"]])
        self.assertEqual(self.api("v1/clients",dict(inbounds=[iid],name="no")).status_code,400)
        with self.web.session_transaction() as s:
            s.clear()
            s.update(role="admin",u=3,v="0")
        self.assertIn(self.web.get(url).status_code,(401,403))

    def test_mt_personal_active_and_mixed_subscription(self):
        p = self.p
        ib = self.mt_inbound(max_tcp=12)
        c = self.client(inbounds=[self.ib,ib["id"]])
        row = p.q("SELECT * FROM client_inbound WHERE inbound_id=?",(ib["id"],),True)
        token = row["vuuid"]
        self.assertRegex(token,"^[0-9a-f]{32}$")
        url = "/sub/"+c["token"]
        link = "https://t.me/proxy?server=proxy.example.org&port=443&secret=dd"+token
        self.assertEqual(self.web.get(url+"?format=telegram").get_data(as_text=True),link)
        self.assertEqual(self.web.get(url+"?format=json").get_json()[1]["uri"],link.replace("https://t.me/proxy","tg://proxy"))
        self.assertNotIn(token,self.web.get(url+"?format=raw").get_data(as_text=True))
        self.assertIn(token,self.web.get(url+"?format=html").get_data(as_text=True))
        self.assertIn(link,self.web.get(url+f'/{ib["id"]}.conf').get_data(as_text=True))
        if p.qrcode:
            self.assertEqual(self.web.get(url+f'/{ib["id"]}.svg').status_code,200)
        cfg = p.mt_config(ib)
        self.assertIn(token,cfg)
        self.assertIn("USER_MAX_TCP_CONNS = {'u1': 12}",cfg)
        self.assertNotIn(token,p.mt_config(ib,mask=True))
        p.x("UPDATE clients SET expiry=1")
        self.assertNotIn(token,p.mt_config(ib))
        self.assertEqual(self.web.get(url+"?format=telegram").status_code,403)
        self.assertNotIn(token,self.web.get(url+"?format=html").get_data(as_text=True))
        p.x("UPDATE clients SET expiry=0,enabled=0")
        self.assertNotIn(token,p.mt_config(ib))

    def test_mt_personal_regen_and_bulk(self):
        p = self.p
        ib = self.mt_inbound(mode="classic")
        iid = ib["id"]
        r = self.api("v1/clients",dict(name="group",count=2,inbounds=[iid]))
        clients = r.get_json()["clients"]
        first,other = [c["links"][0]["mt"]["secret"] for c in clients]
        self.assertNotEqual(first,other)
        self.assertEqual(len(first),32)
        cid = clients[0]["id"]
        before = p.q("SELECT * FROM clients WHERE id=?",(cid,),True)
        res = self.api(f"clients/{cid}/telegram/{iid}/rotate",{})
        self.assertEqual(res.status_code,200,res.data)
        self.assertNotIn(first,p.mt_config(ib))
        self.assertIn(other,p.mt_config(ib))
        self.assertEqual(p.q("SELECT * FROM clients WHERE id=?",(cid,),True),before)
        p.x("UPDATE inbounds SET exclude_sub=1 WHERE id=?",(iid,))
        self.assertFalse(self.web.get("/sub/"+before["token"]+"?format=telegram").data)

    def test_mt_reject_invalid_settings_and_collisions(self):
        p = self.p
        data = dict(name="invalid",port=35571,proto="mtproto")
        for opts in [dict(mode="tls",domain=""),dict(mode="bad"),dict(dual=True,listen="::1"),
                     dict(listen="not-address"),dict(access="shared",secret="abc"),dict(rotate=True),
                     dict(max_tcp=-1),dict(handshake=400),dict(ad_tag="not-tag"),dict(dual="false"),
                     dict(mode="tls",domain="demo.com\nPORT=20"),dict(proxy_protocol=True),
                     dict(extra_server="something"),dict(access="other")]:
            with self.subTest(opts=opts):
                self.assertEqual(self.api("inbounds",dict(data,mt=opts)).status_code,400)
        for bad in [dict(port=p.PANEL_PORT),dict(port=65536),dict(endpoint="https://demo.org"),dict(node_id=1)]:
            self.assertEqual(self.api("inbounds",{**data,**bad}).status_code,400)
        ib = self.mt_inbound()
        for port in [ib["port"],p.xray_api_port(ib)]:
            self.assertEqual(self.api("inbounds",dict(data,port=port)).status_code,400)
        self.assertEqual(self.api("inbounds",dict(data,port=34010)).status_code,200)  # WG uses UDP

    def test_mt_update_preserves_and_rotates_secret(self):
        p = self.p
        ib = self.mt_inbound(access="shared")
        iid,key = ib["id"],ib["private_key"]
        d = dict(name="tg",proto="mtproto",mt=dict(access="shared"),port=ib["port"])
        with patch.object(p,"teardown",return_value=""):
            def save(opts):
                d["mt"]=opts
                return self.api(f"inbounds/{iid}",d,"PUT")
            def current():
                return p.q("SELECT private_key FROM inbounds WHERE id=?",(iid,),True)[0]
            self.assertEqual(save(dict(mode="classic")).status_code,200)
            self.assertEqual(current(),key)
            self.assertEqual(save(dict(access="personal")).status_code,400)
            with patch.object(p,"apply_inbound",side_effect=["failure",""]):
                self.assertEqual(save(dict(rotate=True)).status_code,409)
            self.assertEqual(current(),key)
            self.assertEqual(save(dict(rotate=True)).status_code,200)
            self.assertNotEqual(current(),key)

    def test_mt_stats_restarts_and_quota(self):
        p = self.p
        ib = self.mt_inbound()
        cid = self.client(inbounds=[ib["id"]])["id"]
        def record(rx,tx):
            p._mt_charge(ib,{"u"+str(cid):dict(octets_from=rx,octets_to=tx,connects_curr=1)})
        record(10,25)
        record(10,25)
        record(13,30)
        record(1,2)
        c = p.q("SELECT * FROM clients WHERE id=?",(cid,),True)
        self.assertEqual((c["up_bytes"],c["down_bytes"]),(14,32))
        self.assertTrue(c["last_seen"])
        p.x("UPDATE clients SET limit_bytes=46")
        self.assertIn("USERS = {}",p.mt_config(ib))
        with patch.object(p,"mt_metrics",return_value={}):
            p.collect_stats()
        self.assertFalse(p.q("SELECT enabled FROM clients",(),True)[0])

    def test_mt_core_integrity_and_private_file(self):
        import io
        p = self.p
        p.MT_DIR = str(self.root/"core")
        p.MT_UNIT = str(self.root/"sepipanel-mt@.service")
        p.run = lambda cmd,**kw:(0,"systemd 252","")
        with patch.object(p.urllib.request,"urlopen",return_value=io.BytesIO(b"unexpected")):
            with self.assertRaises(p.Err):
                p.mt_prepare()
        self.assertFalse(Path(p.MT_UNIT).exists())
        core = b"# fixture only"
        p.MT_SHA = p.hashlib.sha256(core).hexdigest()
        with patch.object(p.urllib.request,"urlopen",return_value=io.BytesIO(core)):
            p.mt_prepare()
        ib = self.mt_inbound(access="shared")
        with patch.object(p,"mt_metrics",return_value={"shared":{}}):
            self.assertEqual(p.apply_mt(ib),"")
            path = Path(p.mt_path(ib))
            self.assertEqual(path.stat().st_mode & 0o777,0o600)
            self.assertIn("METRICS_LISTEN_ADDR_IPV4 = '127.0.0.1'",path.read_text())
            self.assertNotIn(ib["private_key"],Path(p.MT_UNIT).read_text())
            self.assertFalse(p.mt_teardown(ib))
            self.assertFalse(path.exists())


    def make_group(self, ids, name="اروپا"):
        r=self.api("groups",dict(name=name,inbound_ids=ids))
        self.assertEqual(r.status_code,201,r.data)
        return r.get_json()["id"]

    def group_wg(self):
        return self.p.x("INSERT INTO inbounds(name,port,address4,public_key) VALUES('west',34210,'10.45.0.1/24','demo')")

    def test_group_propagation_isolated_and_stable(self):
        p=self.p
        wide=self.group_wg()
        mt=self.mt_inbound()["id"]
        gid=self.make_group([wide,mt])
        other=self.make_group([wide],"آسیا")
        r=self.api("v1/clients",dict(group_id=gid,count=3,name="gp",days=20,limit_gb=8))
        self.assertEqual(r.status_code,201,r.data)
        members=r.get_json()["clients"]
        outside=self.api("v1/clients",dict(group_id=other,name="outside")).get_json()["clients"][0]
        self.assertEqual(members[0]["group_name"],"اروپا")
        self.assertEqual(len(self.web.get(f"/ops/api/v1/clients?group_id={gid}").get_json()["clients"]),3)
        p.x("UPDATE clients SET down_bytes=22")
        p.x("UPDATE clients SET enabled=0 WHERE id=?",(members[1]["id"],))
        before=p.q("SELECT * FROM clients")
        same=p.q("SELECT * FROM client_inbound WHERE inbound_id=? ORDER BY client_id",(wide,))
        ss=self.api("inbounds",dict(name="myss",proto="ss",port=41230)).get_json()["id"]
        with patch.object(p,"apply_inbound",return_value="") as apply:
            r=self.api(f"groups/{gid}",dict(name="new",inbound_ids=[wide,ss]),"PUT")
            self.assertEqual(r.status_code,200,r.data)
            self.assertEqual([i.args[0] for i in apply.call_args_list],sorted([mt,ss]))
        self.assertEqual(p.q("SELECT * FROM clients"),before)
        self.assertEqual(p.q("SELECT * FROM client_inbound WHERE inbound_id=? ORDER BY client_id",(wide,)),same)
        for c in members:
            self.assertEqual(p.client_inbounds(c["id"]),{wide,ss})
        self.assertEqual(p.client_inbounds(outside["id"]),{wide})
        self.assertEqual(self.web.get('/sub/'+members[1]["token"]).status_code,403)
        items=self.web.get('/sub/'+members[0]["token"]+"?format=json").get_json()
        self.assertEqual({i["inbound"] for i in items},{"west","myss"})
        self.assertEqual(self.web.get("/ops/api/state").get_json()["groups"][0]["client_count"],3)

    def test_group_full_network_rollback_and_stale_edit(self):
        p=self.p
        wide=self.group_wg()
        gid=self.make_group([wide])
        self.assertEqual(self.api("v1/clients",dict(group_id=gid,count=3,name="gp")).status_code,201)
        earlier=p.q("SELECT * FROM client_inbound")
        d=dict(name="changed",inbound_ids=[self.ib],revision=1)
        with patch.object(p,"apply_inbound") as apply:
            self.assertEqual(self.api(f"groups/{gid}",d,"PUT").status_code,400)
            apply.assert_not_called()
        self.assertEqual(p.q("SELECT * FROM client_inbound"),earlier)
        self.assertEqual(p._group_ids(gid),{wide})
        self.assertEqual(p.group_list()[0]["name"],"اروپا")
        d["inbound_ids"]=[wide]
        self.assertEqual(self.api(f"groups/{gid}",d,"PUT").status_code,200)
        self.assertEqual(self.api(f"groups/{gid}",d,"PUT").status_code,409)
        self.assertFalse(p.q("PRAGMA foreign_key_check"))

    def test_group_legacy_bulk_and_detach(self):
        p=self.p
        old=self.client()
        cid=old["id"]
        wide=self.group_wg()
        gid=self.make_group([wide,self.ib])
        stored=p.q("SELECT * FROM client_inbound",(),True)
        self.assertIsNone(old["group_id"])
        self.assertEqual(self.api("clients/bulk",dict(ids=[cid],action="group",group_id=gid)).status_code,200)
        self.assertEqual(p.client_inbounds(cid),{self.ib,wide})
        self.assertEqual(p.q("SELECT * FROM client_inbound WHERE inbound_id=?",(self.ib,),True),stored)
        self.assertEqual(self.api(f"clients/{cid}",dict(note="ok"),"PUT").status_code,200)
        self.assertEqual(self.api(f"clients/{cid}",dict(links=[]),"PUT").status_code,400)
        self.assertEqual(self.api("clients/bulk",dict(ids=[cid],action="detach",inbound_ids=[wide])).status_code,400)
        self.assertEqual(self.api(f"groups/{gid}",{},"DELETE").status_code,400)
        self.assertEqual(self.api(f"inbounds/{wide}",{},"DELETE").status_code,400)
        self.assertEqual(self.api("clients/bulk",dict(ids=[cid],action="ungroup")).status_code,200)
        self.assertEqual(self.api(f"groups/{gid}",{},"DELETE").status_code,200)
        self.assertEqual(p.client_inbounds(cid),{self.ib,wide})
        self.assertFalse(p.q("SELECT * FROM group_inbounds"))

    def test_group_api_permissions_and_move(self):
        p=self.p
        wide=self.group_wg()
        gid=self.make_group([wide])
        second=self.make_group([self.ib],"دوم")
        key=self.api("apikeys",dict(name="bot")).get_json()["key"]
        web=p.app.test_client()
        h={"Authorization":"Bearer "+key}
        self.assertEqual(web.get("/ops/api/groups",headers=h).status_code,403)
        self.assertEqual(web.post("/ops/api/groups",json={},headers=h).status_code,403)
        listing=web.get("/ops/api/v1/groups",headers=h).get_json()["groups"]
        self.assertNotIn("client_count",listing[0])
        self.assertEqual(listing[0]["subscription_ids"],[wide])
        base="/ops/api/v1/clients"
        payload=dict(group_id=gid,external_id="order",name="first")
        c=web.post(base,json=payload,headers=h).get_json()["clients"][0]
        self.assertTrue(web.post(base,json=payload,headers=h).get_json()["existing"])
        path=base+"/"+str(c["id"])+"/group"
        moved=web.put(path,json=dict(group_id=second),headers=h).get_json()["client"]
        self.assertEqual(moved["sub_url"],c["sub_url"])
        self.assertEqual(moved["group_id"],second)
        self.assertEqual(p.client_inbounds(c["id"]),{self.ib})
        aid=p.x("INSERT INTO admins(username,pass_hash,ver) VALUES('seller','unused','v')")
        with self.web.session_transaction() as s:
            s.update(role="admin",aid=aid,av="v")
        self.assertEqual(self.api("groups",{}).status_code,403)
        self.assertEqual(self.api(f"v1/clients/{c['id']}/group",dict(group_id=gid),"PUT").status_code,404)
        seller=self.api("v1/clients",dict(name="seller-user",group_id=gid)).get_json()["clients"][0]
        self.assertEqual(seller["owner_id"],aid)
        self.assertEqual(self.web.get("/ops/api/state").get_json()["groups"],listing)
        self.assertIsNone(web.put(path,json={"group_id":None},headers=h).get_json()["client"]["group_id"])
        self.assertEqual(p.client_inbounds(c["id"]),{self.ib})

    def test_group_bad_requests_and_public_proxy(self):
        p=self.p
        shared=self.mt_inbound(access="shared")
        for bad in ([],[True],[999999],[self.ib,self.ib],[shared["id"]],["2"],None):
            self.assertEqual(self.api("groups",dict(name="bad",inbound_ids=bad)).status_code,400)
        gid=self.make_group([self.ib])
        for bad in ({"inbounds":[self.ib]}, {"links":[]},{"group_id":None},{"group_id":True},{"group_id":1234}):
            d={"group_id":gid,"name":"bad",**bad}
            self.assertEqual(self.api("v1/clients",d).status_code,400)
        p.x("UPDATE inbounds SET enabled=0 WHERE id=?",(self.ib,))
        self.assertEqual(self.api("v1/clients",dict(name="no",group_id=gid)).status_code,400)
        self.assertEqual(p.group_list()[0]["subscription_ids"],[])
        self.assertFalse(p.q("SELECT * FROM clients"))
        docs=self.web.get("/ops/api/docs").get_json()["html"]
        self.assertIn("/api/v1/groups",docs)
        self.assertIn("/api/v1/clients/{id}/group",docs)
        self.assertIn("GROUP_ID",docs)

    def test_group_concurrent_members_during_certificate_staging(self):
        p=self.p
        wide=self.group_wg()
        gid=self.make_group([wide])
        ov=p.x("INSERT INTO inbounds(name,port,address4,proto) VALUES('vpn',25252,'10.0.0.1/24','ovpn')")
        self.api("v1/clients",dict(group_id=gid,name="original"))
        def extra(ib):
            self.assertFalse(p._db.in_transaction)
            p.x("INSERT INTO clients(name,token,group_id) VALUES('concurrent','second',?)",(gid,))
            return (ib["pki"],p.ovpn_of(ib)["keytype"],"cn","crt","key")
        with patch.object(p,"_issue_cert",side_effect=extra):
            self.assertEqual(self.api(f"groups/{gid}",dict(name="gp",inbound_ids=[wide,ov]),"PUT").status_code,400)
        self.assertEqual(p._group_ids(gid),{wide})
        self.assertFalse(p.q("SELECT 1 FROM client_inbound WHERE inbound_id=?",(ov,)))

    def test_group_node_guard_and_partial_service_failure(self):
        p=self.p
        nid=p.x("INSERT INTO nodes(name,address) VALUES('remote','node.example')")
        iid=p.x("INSERT INTO inbounds(name,port,proto,address4,node_id) VALUES('vl',46333,'vless','',?)",(nid,))
        gid=self.make_group([self.ib])
        c=self.api("v1/clients",dict(name="item",group_id=gid)).get_json()["clients"][0]
        with patch.object(p,"apply_inbound",return_value="offline"):
            r=self.api(f"groups/{gid}",dict(name="gp",inbound_ids=[iid]),"PUT")
            self.assertEqual(r.status_code,202)
            self.assertTrue(r.get_json()["partial"])
        self.assertEqual(p.client_inbounds(c["id"]),{iid})
        with patch.object(p,"vless_teardown_remote") as stop:
            self.assertEqual(self.api(f"nodes/{nid}?force=1",{},"DELETE").status_code,400)
            stop.assert_not_called()


    def test_group_large_batch_dual_stack(self):
        p=self.p
        first=self.mt_inbound()["id"]
        gid=self.make_group([first])
        wide=self.group_wg()
        p.x("UPDATE inbounds SET address6='fd00::1/112' WHERE id=?",(wide,))
        rows=[("user"+str(i),"token"+str(i),gid) for i in range(150)]
        with p.transaction():
            p._db.executemany("INSERT INTO clients(name,token,group_id) VALUES(?,?,?)",rows)
            p.x("INSERT INTO client_inbound(client_id,inbound_id,ip4) SELECT id,?,' ' FROM clients",(first,))
            p.sync_inbound_clients(first)
        old=p.q("SELECT vuuid FROM client_inbound WHERE inbound_id=? ORDER BY client_id",(first,))
        result=self.api(f"groups/{gid}",dict(name="all",inbound_ids=[first,wide]),"PUT")
        self.assertEqual(result.status_code,200,result.data)
        self.assertEqual(result.get_json()["count"],150)
        links=p.q("SELECT * FROM client_inbound WHERE inbound_id=?",(wide,))
        for key in ("ip4","ip6","psk"):
            self.assertEqual(len({r[key] for r in links if r[key]}),150)
        self.assertNotIn("fd00::1",{r["ip6"] for r in links})
        self.assertEqual(old,p.q("SELECT vuuid FROM client_inbound WHERE inbound_id=? ORDER BY client_id",(first,)))

    def test_group_custom_and_excluded_inbounds(self):
        p=self.p
        cid=self.api("inbounds",dict(name="special",proto="ss",port=41231,xcfg=dict(custom_sub=1))).get_json()["id"]
        wide=self.group_wg()
        p.x("UPDATE inbounds SET exclude_sub=1 WHERE id=?",(wide,))
        gid=self.make_group([self.ib])
        c=self.api("v1/clients",dict(group_id=gid,name="mix")).get_json()["clients"][0]
        u="/sub/"+c["token"]
        self.assertEqual(self.api(f"groups/{gid}",dict(name="mix",inbound_ids=[wide,cid]),"PUT").status_code,200)
        self.assertEqual(p.group_list()[0]["subscription_ids"],[cid])
        self.assertEqual(len(self.web.get(u+"/custom").get_json()),1)
        self.assertEqual(len(self.web.get(u+"?format=json").get_json()),1)
        self.assertEqual(self.api(f"groups/{gid}",dict(name="mix",inbound_ids=[self.ib]),"PUT").status_code,200)
        self.assertEqual(self.web.get(u+"/custom").get_json(),[])
        self.assertFalse(self.web.get(f"/ops/api/v1/clients/{c['id']}").get_json()["client"]["custom_sub_url"])


    def test_move_snapshot(self):
        import sqlite3
        import tarfile
        import subprocess
        p = self.p
        p._MOVE_MENU = str(Path(__file__).resolve().parents[1]/"sepipanel.sh")
        p.x("UPDATE inbounds SET endpoint='192.0.2.1'")
        self.client()
        with tempfile.TemporaryDirectory() as folder:
            pack = p.migration_pack(folder,"192.0.2.1","192.0.2.2")
            with tarfile.open(pack) as tf:
                self.assertIn("sepipanel.db",tf.getnames())
            subprocess.run(["bash","-n","restore.sh"],cwd=folder,check=True)
            subprocess.run(["sha256sum","-c","--quiet","manifest"],cwd=folder,check=True)
            db = sqlite3.connect(Path(folder)/"sepipanel.db")
            self.assertEqual(db.execute("SELECT endpoint FROM inbounds").fetchone()[0],"192.0.2.2")
            self.assertEqual(db.execute("SELECT count(*) FROM clients").fetchone()[0],1)
            self.assertFalse(db.execute("SELECT v FROM settings WHERE k='secret_key'").fetchone())
            db.close()
        self.assertEqual(p.q("SELECT endpoint FROM inbounds",(),True)[0],"192.0.2.1")
        self.assertTrue(p.setting("secret_key"))
        self.assertNotEqual(self.api("migrate",dict(password="bad",download=True)).status_code,200)
        resp=self.api("migrate",dict(password=p.ADMIN_PASS,download=True))
        self.assertEqual(resp.status_code,200)
        resp.close()

    def test_move_host_key_before_auth(self):
        p=self.p
        with patch.object(p.socket,"create_connection"), patch.object(p,"_paramiko") as pm:
            tr=pm.return_value.Transport.return_value.__enter__.return_value
            tr.get_remote_server_key.return_value.asbytes.return_value=b"other"
            p._MOVE_LOCK.acquire()
            with self.assertRaises(p.Err):
                p.migration_job({},"192.0.2.1",22,"a"*43,"example","")
            tr.auth_password.assert_not_called()
            self.assertFalse(p._MOVE_LOCK.locked())

    def test_warp_trace_and_guard(self):
        p=self.p
        self.assertNotEqual(self.api("warp/setup",{}).status_code,200)
        p.run=lambda *a,**kw:(0,"warp=on\nloc=DE","")
        self.assertTrue(self.web.get("/ops/api/warp").get_json()["connected"])
        with self.assertRaises(p.Err):
            p._parse_exit({},lambda k:"warp",2)
        p.x("UPDATE inbounds SET port=40000")
        with self.assertRaises(p.Err):
            p.warp_port_check()

    def test_warp_setup_stops_before_connect_if_mode_fails(self):
        p=self.p
        cmds=[]
        def run(cmd, **kwargs):
            cmds.append(cmd)
            return (int(cmd[-2:] in (["registration","show"],["mode","proxy"])), "", "")
        p.run=run
        with patch.object(p,"_bindable",return_value=True), patch.object(p.shutil,"which",return_value="/bin/warp-cli"), patch.object(p.time,"sleep"):
            with self.assertRaises(p.Err):
                p.warp_setup({})
        self.assertEqual(cmds[-1][-2:],["mode","proxy"])

    def test_migration_requires_secure_origin(self):
        response=self.web.post("/ops/api/migrate",json={"password":self.p.ADMIN_PASS,"download":True},
                               headers={"X-Requested-With":"sepipanel"},environ_overrides={"REMOTE_ADDR":"192.0.2.1"})
        self.assertEqual(response.status_code,400)
        self.assertIn("HTTPS",response.get_json()["error"])

    def test_arvan_dns_no_overwrite_or_token_echo(self):
        p = self.p
        data = dict(key="Apikey mock-key-only", action="create", host="a.example.org",
                    confirm="a.example.org", zone="example.org", ip="8.8.8.8")
        rows = {"data":[dict(type="a", name="a", cloud=True, value=[{"ip":"8.8.8.8"}])]}
        with patch.object(p,"_arvan_request",return_value=rows) as api:
            self.assertEqual(self.api("arvan/dns",data).status_code,400)
            self.assertEqual(api.call_count,1)
        with patch.object(p,"_arvan_request",side_effect=[{"data":[]},{},rows]) as api:
            resp=self.api("arvan/dns",data)
            self.assertTrue(resp.get_json()["verified"])
            self.assertNotIn(b"mock-key",resp.data)
            self.assertEqual(api.call_args_list[1][0][2]["name"],"a")
        with patch.object(p,"_arvan_request") as api:
            data["ip"]="127.0.0.1"
            self.assertEqual(self.api("arvan/dns",data).status_code,400)
            api.assert_not_called()

    def test_arvan_no_local_probes(self):
        p=self.p
        with patch.object(p.socket,"getaddrinfo",return_value=[(2,1,6,"",("127.0.0.1",443))]), \
                patch.object(p.socket,"create_connection") as connect:
            with self.assertRaises(p.Err):
                p._arvan_probe("bad.example.org",dict(transport="ws"))
            connect.assert_not_called()
        self.assertEqual(self.api("arvan/check/1",dict(host="test.example.org")).status_code,400)

    def test_arvan_websocket_verifies_challenge(self):
        p=self.p
        with patch.object(p.socket,"getaddrinfo",return_value=[(2,1,6,"",("8.8.8.8",443))]), \
                patch.object(p.socket,"create_connection"), patch.object(p.ssl,"create_default_context") as ctx, \
                patch.object(p.secrets,"token_bytes",return_value=b"the sample nonce"):
            sock=ctx.return_value.wrap_socket.return_value.__enter__.return_value
            sock.recv.return_value=(b"HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\n"
                                    b"Connection: Upgrade\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=\r\n\r\n")
            o=dict(transport="ws",path="/connect")
            self.assertEqual(p._arvan_probe("a.example.org",o)["stage"],"upgraded")
            sock.recv.return_value=b"HTTP/1.1 101 Switching Protocols\r\n\r\n"
            self.assertEqual(p._arvan_probe("a.example.org",o)["stage"],"WebSocket")

    def test_arvan_dns_limits(self):
        p = self.p
        data = dict(key="sample-key",action="zones")
        with patch.object(p,"_arvan_request",side_effect=[
                dict(meta=dict(last_page=2),data=[dict(domain="example.org")]),
                dict(meta=dict(last_page=2),data=[dict(domain="example.net")])]) as upstream:
            self.assertEqual(self.api("arvan/dns",data).get_json()["zones"],["example.org","example.net"])
            self.assertEqual(upstream.call_count,2)
            remote=self.web.post("/ops/api/arvan/dns",json=data,headers={"X-Requested-With":"sepipanel"},
                                 environ_overrides={"REMOTE_ADDR":"192.0.2.1"})
            self.assertEqual(remote.status_code,400)
            self.assertEqual(upstream.call_count,2)
            with self.web.session_transaction() as sess:
                sess.clear()
            self.assertEqual(self.api("arvan/dns",data).status_code,401)
            self.assertEqual(upstream.call_count,2)
