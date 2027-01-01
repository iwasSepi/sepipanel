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
        with patch.object(p, "teardown") as stop:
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

