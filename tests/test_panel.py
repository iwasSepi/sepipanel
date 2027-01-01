"""Offline regression tests. The panel and its SQLite database live in a temporary directory."""
import http.client
import importlib.util
import io
from pathlib import Path
import shutil
import socket
import ssl
import subprocess
import tempfile
import threading
import time
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]


def eventually(fn):
    deadline = time.monotonic() + 3
    while not fn():
        if time.monotonic() > deadline:
            raise AssertionError("condition did not become true")
        time.sleep(.01)


class PanelTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.folder = Path(cls.tmp.name)
        path = cls.folder / "sepipanel.py"
        shutil.copyfile(ROOT / path.name, path)
        spec = importlib.util.spec_from_file_location("panel_test", path)
        cls.p = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cls.p)
        cls.p.set_setting("panel_path", "private-test")
        cls.p.x("INSERT INTO clients (name, token) VALUES ('test', 'test-token')")
        cls.cert = str(cls.folder / "cert.pem")
        cls.key = str(cls.folder / "key.pem")
        subprocess.run(["openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes",
                        "-keyout", cls.key, "-out", cls.cert, "-days", "1",
                        "-subj", "/CN=localhost", "-addext", "subjectAltName=IP:127.0.0.1"],
                       check=True, capture_output=True)

    @classmethod
    def tearDownClass(cls):
        cls.p._db.close()
        cls.tmp.cleanup()

    def serve(self, tls):
        p = self.p
        p.RUN["tls"] = tls
        p.set_setting("tls_cert", self.cert if tls else "")
        p.set_setting("tls_key", self.key if tls else "")
        server = p.PanelServer("127.0.0.1", 0, p.app, (self.cert, self.key) if tls else None)
        self.addCleanup(server.server_close)
        threading.Thread(target=server.serve_forever, args=(.02,), daemon=True).start()
        self.addCleanup(server.shutdown)
        return server.server_address

    def test_https_stays_available_and_reclaims_idle_slot(self):
        p = self.p
        with patch.object(p, "TLS_TIMEOUT", 1):
            addr = self.serve(True)
            before = p.health_snapshot()
            ctx = ssl.create_default_context(cafile=self.cert)
            with socket.create_connection(addr, timeout=3) as waiting:
                eventually(lambda: p.health_snapshot()["active"] == 1)
                with self.assertLogs("werkzeug", level="INFO") as logs:
                    for path in ("/private-test/", "/sub/test-token"):
                        conn = http.client.HTTPSConnection(*addr, context=ctx, timeout=2)
                        try:
                            conn.request("GET", path)
                            r = conn.getresponse()
                            r.read()
                            self.assertEqual(r.status, 200)
                            if path.startswith("/sub/"):
                                self.assertTrue(r.getheader("Profile-Web-Page-Url").startswith("https://"))
                        finally:
                            conn.close()
                self.assertNotIn("test-token", str(logs.output))
                self.assertNotIn("private-test", str(logs.output))
                self.assertEqual(waiting.recv(1), b"")
            eventually(lambda: p.health_snapshot()["active"] == 0)
            after = p.health_snapshot()
            self.assertEqual(after["tls_timeouts"], before["tls_timeouts"] + 1)
            self.assertEqual(after["sub_ok"], before["sub_ok"] + 1)

    def test_capacity_recovers(self):
        p = self.p
        with patch.object(p, "WEB_LIMIT", 1):
            addr = self.serve(False)
            before = p.health_snapshot()["rejected"]
            with socket.create_connection(addr, timeout=2):
                eventually(lambda: p.health_snapshot()["active"] == 1)
                with socket.create_connection(addr, timeout=2) as second:
                    self.assertEqual(second.recv(1), b"")
            eventually(lambda: p.health_snapshot()["active"] == 0)
            self.assertEqual(p.health_snapshot()["rejected"], before + 1)
            c = http.client.HTTPConnection(*addr, timeout=2)
            try:
                c.request("GET", "/private-test/")
                self.assertEqual(c.getresponse().status, 200)
            finally:
                c.close()

    def test_health_permissions_and_errors(self):
        p = self.p
        client = p.app.test_client()
        url = "/private-test/api/sys"
        self.assertEqual(client.get(url).status_code, 401)
        self.assertEqual(client.get("/").status_code, 404)
        before = p.health_snapshot()["sub_errors"]
        self.assertEqual(client.get("/sub/nonexistent").status_code, 404)
        self.assertEqual(p.health_snapshot()["sub_errors"], before)
        with patch.object(p, "sub_data", side_effect=RuntimeError("test")), self.assertLogs("sepipanel"):
            self.assertEqual(client.get("/sub/test-token").status_code, 500)
        with client.session_transaction() as session:
            session.update(u=1, v="0", role="super")
        with patch.object(p, "run", return_value=(1, "", "")):
            health = client.get(url).get_json()["health"]
        self.assertEqual(health["sub_errors"], before + 1)
        self.assertNotIn("test-token", str(health))

    def test_one_check_per_node(self):
        p = self.p
        done = threading.Event()
        with patch.object(p, "node_cycle", side_effect=lambda n: done.wait(3)) as cycle:
            p.start_node_check({"id": 2})
            p.start_node_check({"id": 2})
            p.start_node_check({"id": 3})
            eventually(lambda: cycle.call_count == 2)
            self.assertEqual(p.health_snapshot()["node_checks"], 2)
            done.set()
            eventually(lambda: p.health_snapshot()["node_checks"] == 0)
        with patch.object(threading.Thread, "start", side_effect=RuntimeError):
            with self.assertRaises(RuntimeError):
                p.start_node_check({"id": 2})
        self.assertEqual(p.health_snapshot()["node_checks"], 0)

    def test_tunnel_query_coalescing(self):
        p = self.p
        done = threading.Event()
        with patch.object(p, "bp_node_list", side_effect=lambda n: (done.wait(2), "")) as fetch:
            job1 = p.bp_fetch({"id": 7})
            job2 = p.bp_fetch({"id": 7})
            self.assertIs(job1[0], job2[0])
            done.set()
            self.assertTrue(job1[0].wait(3))
            self.assertEqual(fetch.call_count, 1)

    def test_version(self):
        p = self.p
        self.assertEqual(p.PANEL_VERSION, (ROOT / "VERSION").read_text().strip())
        with patch.object(p.urllib.request, "urlopen", return_value=io.BytesIO(b"9.0.0\n")):
            p.check_update()
            self.assertTrue(p.update_info()["available"])

    def session_client(self, admin=None):
        client = self.p.app.test_client()
        with client.session_transaction() as sess:
            sess.update(u=1, v="0", role="admin" if admin else "super", aid=admin, av="A")
        return client

    def test_bulk_is_atomic_and_preserves_manual_disable(self):
        p = self.p
        ids = [p.x("INSERT INTO clients(name,token,limit_bytes,down_bytes,enabled,reason) VALUES (?,?,?,?,?,?)",
                   (name, name, 10*1024**3, used*1024**3, 0, why))
               for name, used, why in (("first", 2, "disabled"), ("second", 10, "limit"))]
        cl = self.session_client()
        def apply(action, amount):
            return cl.post("/private-test/api/clients/bulk", json=dict(ids=ids, action=action, amount=amount),
                           headers={"X-Requested-With": "sepipanel"})
        self.assertEqual(apply("set", 5).status_code, 400)
        self.assertEqual(p.q("SELECT limit_bytes FROM clients WHERE id=?", (ids[0],), True)[0], 10*1024**3)
        self.assertEqual(apply("add", 2).status_code, 200)
        rows = p.q("SELECT enabled, limit_bytes FROM clients WHERE id IN (?,?) ORDER BY id", ids)
        self.assertEqual([tuple(r) for r in rows], [(0, 12*1024**3), (1, 12*1024**3)])
        self.assertEqual(apply("renew", 7).status_code, 400)
        for i in ids:
            p.x("UPDATE clients SET expiry=? WHERE id=?", (p.now()-86400, i))
        before = p.now()
        self.assertEqual(apply("renew", 3).status_code, 200)
        self.assertGreaterEqual(p.q("SELECT expiry FROM clients WHERE id=?", (ids[1],), True)[0], before+3*86400)
        self.assertEqual(apply("disable", "").status_code, 200)
        self.assertEqual(apply("enable", "").status_code, 200)
        ids.append(ids[0])
        self.assertEqual(apply("add", 1).status_code, 400)

    def test_reseller_scope(self):
        p = self.p
        aid = p.x("INSERT INTO admins(username,pass_hash,ver) VALUES('seller','unused','A')")
        cid = p.x("INSERT INTO clients(name,token,owner_id) VALUES('mine','mine',?)", (aid,))
        cl = self.session_client(aid)
        params = dict(ids=[cid, 1], action="disable")
        url = "/private-test/api/clients/bulk"
        headers = {"X-Requested-With": "sepipanel"}
        self.assertEqual(cl.post(url, json=params).status_code, 400)
        self.assertEqual(cl.post(url, json=params, headers=headers).status_code, 404)
        self.assertEqual(p.q("SELECT enabled FROM clients WHERE id=?", (cid,), True)[0], 1)
        params["ids"] = [cid]
        self.assertEqual(cl.post(url, json=params, headers=headers).status_code, 200)
        self.assertEqual(cl.get("/private-test/api/dashboard").status_code, 403)
        self.assertEqual(cl.put("/private-test/api/backup/schedule", headers=headers, json={}).status_code, 403)

    def test_dashboard_windows_and_resets(self):
        p = self.p
        cl = self.session_client()
        stamp = p.now()
        p.record_traffic(stamp, (100, 60), (stamp-60, (10, 90)))
        for days, count in [(1, 48), (7, 56), (30, 60)]:
            res = cl.get("/private-test/api/dashboard?days="+str(days)).get_json()
            self.assertEqual(res["count"], count)
            self.assertEqual(res["samples"][-1]["rx"], 90)
            self.assertEqual(res["samples"][-1]["tx"], 0)
            self.assertEqual(res["samples"][-1]["bucket"], count-1)
        self.assertEqual(cl.get("/private-test/api/dashboard?days=2").status_code, 400)
        probe = cl.get("/sub/diagnostic-no-user")
        self.assertEqual(probe.status_code, 404)
        self.assertEqual(probe.headers.get("X-Sepi-Probe"), "ok")

    def test_schedule_and_retention(self):
        import sqlite3
        p = self.p
        cl = self.session_client()
        url = "/private-test/api/backup/schedule"
        for hour, keep, status in [("25:00", 1, 400), ("00:00", 0, 400), ("00:00", 2, 200)]:
            res = cl.put(url, headers={"X-Requested-With": "sepipanel"},
                         json=dict(mode="weekly", hour=hour, keep=keep))
            self.assertEqual(res.status_code, status)
        cfg = p.backup_config()
        self.assertTrue(p.backup_due(cfg, p.now()))
        cfg["last"] = p.now()
        self.assertFalse(p.backup_due(cfg, p.now()+86400))
        self.assertTrue(p.backup_due(cfg, p.now()+8*86400))
        root = self.folder / "backups"
        root.mkdir()
        manual = root / "manual.db"
        manual.touch()
        with patch.object(p, "BACKUP_DIR", str(root)):
            for _ in range(3):
                p.scheduled_backup(2)
        self.assertTrue(manual.exists())
        copies = list(root.glob("sepipanel-auto-*.db"))
        self.assertEqual(len(copies), 2)
        for copy in copies:
            self.assertEqual(copy.stat().st_mode & 0o777, 0o600)
            db = sqlite3.connect(str(copy))
            try:
                self.assertEqual(db.execute("PRAGMA quick_check").fetchone(), ("ok",))
                self.assertEqual(db.execute("SELECT name FROM clients WHERE token='test-token'").fetchone(), ("test",))
            finally:
                db.close()

    def test_node_telemetry(self):
        class Session:
            def run(self, cmd, timeout):
                return 0, "cpu 20 0 20 60 0 0 0 0\nMemTotal: 1000 kB\nMemAvailable: 300 kB", ""
        metrics = self.p.node_metrics(Session(), (50, 30))
        self.assertEqual(metrics["ram"], 70)
        self.assertEqual(metrics["cpu"], 40)
        self.assertGreaterEqual(metrics["latency"], 0)
        values = dict(name="fixture", country="de", address="node.example")
        self.assertEqual(self.p.node_parse(values)["country"], "DE")
        with self.assertRaises(self.p.Err):
            self.p.node_parse(dict(values, country="1234"))


    def test_bulk_sync_once_and_report_post_commit_failure(self):
        p = self.p
        iid = p.x("INSERT INTO inbounds(name,port,address4) VALUES('fixture',12345,'10.10.0.1/24')")
        ids = []
        for name in ("batch-a", "batch-b"):
            cid = p.x("INSERT INTO clients(name,token,expiry) VALUES(?,?,?)", (name,name,p.now()+3600))
            ids.append(cid)
            p.x("INSERT INTO client_inbound(client_id,inbound_id) VALUES(?,?)", (cid,iid))
        cl = self.session_client()
        def change(action):
            return cl.post("/private-test/api/clients/bulk", headers={"X-Requested-With": "sepipanel"},
                           json={"ids": ids, "action": action, "amount": 3}).get_json()
        with patch.object(p, "apply_inbound", side_effect=OSError) as sync:
            self.assertFalse(change("renew")["warn"])
            sync.assert_not_called()
            with self.assertLogs("sepipanel", level="ERROR"):
                result = change("disable")
            self.assertFalse(result["ok"])
            self.assertTrue(result["partial"])
            self.assertFalse(result["applied"])
            self.assertIn(str(iid), result["warn"])
            sync.assert_called_once_with(iid)
        self.assertEqual(p.q("SELECT SUM(enabled) FROM clients WHERE id IN (?,?)", ids, True)[0], 0)


    def test_update_button_response(self):
        p = self.p
        client = self.session_client()
        path = "/private-test/api/update/check"
        headers = {"X-Requested-With": "sepipanel"}
        with patch.dict(p.UPD):
            for version, available in [(p.PANEL_VERSION, False), ("9.0.0", True)]:
                with patch.object(p.urllib.request, "urlopen", return_value=io.BytesIO(version.encode())):
                    response = client.post(path, headers=headers)
                self.assertEqual(response.status_code, 200)
                data = response.get_json()
                self.assertEqual(data["latest"], version)
                self.assertEqual(data["source"], "branch")
                self.assertEqual(data["available"], available)
                self.assertEqual(data["err"], "")
            with patch.object(p.urllib.request, "urlopen", side_effect=TimeoutError):
                response = client.post(path, headers=headers)
            self.assertEqual(response.status_code, 200)
            self.assertTrue(response.get_json()["err"])
            self.assertFalse(response.get_json()["available"])
            self.assertEqual(response.get_json()["latest"], "")
            with patch.object(p.urllib.request, "urlopen",
                              side_effect=[TimeoutError(), io.BytesIO(b'{"tag_name":"v1.0.0"}')]):
                data = client.post(path, headers=headers).get_json()
            self.assertEqual(data["source"], "release")
            self.assertEqual(data["latest"], "1.0.0")
            self.assertFalse(data["available"])

    def xray_fixture(self, proto, port, **options):
        p = self.p
        obj = p.parse_inbound(dict(name="fixture"+str(port), port=port, proto=proto,
                                   endpoint="test.example", xcfg=options))
        cols = p.IB_COLS
        iid = p.x("INSERT INTO inbounds("+",".join(cols)+") VALUES("+",".join("?"*len(cols))+")",
                  tuple(obj[k] for k in cols))
        return p.q("SELECT * FROM inbounds WHERE id=?", (iid,), True)

    def test_xray_fallbacks_and_pins(self):
        p = self.p
        rules = [dict(name="one.example", path="/app", alpn="http/1.1", xver=1, dest="8000"),
                 dict(name="two.example", dest="[::1]:9000")]
        ib = self.xray_fixture("trojan", 25101, security="tls", tls_mode="self", max_ver="1.3",
                               resume_tls=1, fallback_rules=rules, fallback_dest="8080", custom_sub=1)
        cid = p.x("INSERT INTO clients (name,token) VALUES('tls','tls-test')")
        p.add_or_update_link(cid, ib, {})
        inbound = p.xray_build(ib)["inbounds"][1]
        self.assertEqual([r["dest"] for r in inbound["settings"]["fallbacks"]], [8000, "[::1]:9000", 8080])
        tls = inbound["streamSettings"]["tlsSettings"]
        self.assertEqual(tls["maxVersion"], "1.3")
        self.assertTrue(tls["enableSessionResumption"])
        cl = p.app.test_client()
        path = "/sub/tls-test/custom"
        classic = cl.get(path).get_json()[0]["outbounds"][0]
        flat = cl.get(path+"?format=flat").get_json()[0]["outbounds"][0]
        self.assertEqual(classic["settings"]["servers"][0], flat["settings"])
        self.assertEqual(flat["streamSettings"]["tlsSettings"]["pinnedPeerCertSha256"], p.pki_of(ib)["tls_pcs"])
        self.assertNotIn("allowInsecure", flat["streamSettings"]["tlsSettings"])
        p.x("UPDATE clients SET enabled=0 WHERE id=?", (cid,))
        self.assertEqual(cl.get(path+"?format=flat").status_code, 403)

    def test_xray_transport_links_and_subscriptions(self):
        import json
        from urllib.parse import urlsplit, parse_qs
        p = self.p
        cid = p.x("INSERT INTO clients(name,token) VALUES('sample','custom-test')")
        for n, transport in enumerate(("ws", "httpupgrade", "xhttp")):
            ib = self.xray_fixture("vless", 25110+n, security="none", transport=transport,
                                   host="demo.example", request_headers="X-Test: hello: world",
                                   scMaxBufferedPosts=10, scMinPostsIntervalMs=25, heartbeatPeriod=15,
                                   custom_sub=int(transport!="xhttp"))
            p.add_or_update_link(cid, ib, {})
            opts = p.xray_build(ib)["inbounds"][1]["streamSettings"][transport+"Settings"]
            self.assertEqual(opts["headers"], {"X-Test": "hello: world"})
            self.assertEqual(opts["host"], "demo.example")
            if transport == "xhttp":
                self.assertEqual(opts["scMaxBufferedPosts"], 10)
        cl = p.app.test_client()
        raw = cl.get("/sub/custom-test?format=raw").get_data(as_text=True)
        self.assertEqual(raw.count("vless://"), 1)
        extra = json.loads(parse_qs(urlsplit(raw).query)["extra"][0])
        self.assertEqual(extra["scMinPostsIntervalMs"], 25)
        self.assertNotIn("scMaxBufferedPosts", extra)
        sub = cl.get("/sub/custom-test/custom?format=flat").get_json()
        self.assertEqual(len(sub), 2)
        ws = sub[0]["outbounds"][0]
        self.assertIn("id", ws["settings"])
        self.assertEqual(ws["streamSettings"]["wsSettings"]["heartbeatPeriod"], 15)
        self.assertEqual(sub[1]["outbounds"][0]["streamSettings"]["httpupgradeSettings"]["headers"], extra["headers"])

    def test_ss_sniff_and_socket(self):
        p = self.p
        ib = self.xray_fixture("ss", 25125, sniff_quic=0, metadata_only=1, sniff_ips="10.1.1.1/8, ::1",
                               sniff_domains="domain:example.org", tcpKeepAliveIdle=20, tcpUserTimeout=4000, tfo=1)
        inbound = p.xray_build(ib)["inbounds"][1]
        self.assertEqual(inbound["streamSettings"]["sockopt"],
                         dict(tcpKeepAliveIdle=20, tcpUserTimeout=4000, tcpFastOpen=True))
        self.assertEqual(inbound["sniffing"], dict(enabled=True, routeOnly=False, metadataOnly=True,
                         destOverride=["http","tls"], ipsExcluded=["10.0.0.0/8","::1/128"],
                         domainsExcluded=["domain:example.org"]))
        old = dict(ib, xcfg='{"security":"none","transport":"tcp","flow":""}')
        original = p.xray_build(old)["inbounds"][1]
        self.assertNotIn("streamSettings", original)
        self.assertEqual(original["sniffing"]["destOverride"], ["http", "tls", "quic"])

    def test_xray_validation(self):
        p = self.p
        for bad in [dict(security="tls", tls_mode="self", fallback_rules=[dict(path="/x", dest=70000)]),
                    dict(security="tls", tls_mode="self", min_ver="1.3", max_ver="1.2"),
                    dict(security="tls", tls_mode="self", fallback_rules=[dict(path="/x", dest=80)]*2),
                    dict(tcpUserTimeout="3.5"), dict(v6only=True), dict(sniff_ips="invalid"),
                    dict(transport="ws", request_headers="Host: invalid"),
                    dict(transport="xhttp", request_headers="X-Token: value\rInjected: bad")]:
            with self.subTest(bad=bad), self.assertRaises(p.Err):
                p.parse_inbound(dict(name="invalid", port=25135, proto="vless",
                                     xcfg={"security":"none", **bad}))

    def test_membership_atomic_and_idempotent(self):
        p = self.p
        ids = [p.x("INSERT INTO clients(name,token,enabled) VALUES(?,?,?)", ("member", "bulk14"+str(n), n))
               for n in (0,1)]
        iid = self.xray_fixture("ss", 25141)["id"]
        wg = p.x("INSERT INTO inbounds(name,port,address4,use_psk) VALUES('small',25142,'10.33.0.1/30',0)")
        cl = self.session_client()
        def send(action, targets, client=cl):
            return client.post("/private-test/api/clients/bulk", headers={"X-Requested-With":"sepipanel"},
                               json=dict(action=action, ids=ids, inbound_ids=targets))
        with patch.object(p,"apply_inbound", return_value="") as apply:
            self.assertEqual(send("attach",[iid,wg]).status_code, 400)
            self.assertFalse(p.client_inbounds(ids[0]))
            apply.assert_not_called()
            p.x("UPDATE inbounds SET address4='10.33.0.1/24' WHERE id=?", (wg,))
            self.assertEqual(send("attach",[iid,wg]).status_code, 200)
            self.assertEqual(apply.call_count, 2)
            before = [tuple(r) for r in p.q("SELECT * FROM client_inbound WHERE inbound_id IN (?,?) ORDER BY client_id,inbound_id",(wg,iid))]
            self.assertEqual(len(before), 4)
            self.assertEqual(send("attach",[iid,wg]).status_code, 200)
            self.assertEqual(send("detach",[iid,wg]).status_code, 400)
            self.assertEqual(apply.call_count, 2)
            self.assertEqual(before, [tuple(r) for r in p.q("SELECT * FROM client_inbound WHERE inbound_id IN (?,?) ORDER BY client_id,inbound_id",(wg,iid))])
            self.assertEqual(send("detach",[wg]).status_code, 200)
            self.assertEqual(p.client_inbounds(ids[0]), {iid})
            self.assertEqual(p.q("SELECT enabled FROM clients WHERE id=?", (ids[0],), True)[0], 0)
            aid = p.x("INSERT INTO admins(username,pass_hash,ver) VALUES('seller14','unused','A')")
            self.assertEqual(send("attach",[wg],self.session_client(aid)).status_code, 403)
            self.assertEqual(send("attach",[True]).status_code, 400)
            self.assertEqual(apply.call_count, 3)

    def test_bulk_openvpn_and_l2tp(self):
        import json
        p = self.p
        cid = p.x("INSERT INTO clients(name,token) VALUES('test14','devices14')")
        ov = p.x("INSERT INTO inbounds(name,port,address4,proto,pki) VALUES('vpn14',25151,'10.42.0.1/24','ovpn',?)",
                 (json.dumps(p.ovpn_make_pki('demo','ec')),))
        l2 = p.x("INSERT INTO inbounds(name,port,address4,proto) VALUES('l214',1701,'10.41.0.1/24','l2tp')")
        def send():
            return self.session_client().post("/private-test/api/clients/bulk",
                headers={"X-Requested-With":"sepipanel"}, json=dict(action="attach", ids=[cid], inbound_ids=[ov,l2]))
        sign = p.ovpn_sign
        def rotated(*args):
            self.assertFalse(p._db.in_transaction)
            p.x("UPDATE inbounds SET pki=pki||' ' WHERE id=?", (ov,))
            return sign(*args)
        with patch.object(p, "apply_inbound", return_value="") as apply:
            with patch.object(p,"ovpn_sign",side_effect=rotated):
                self.assertEqual(send().status_code,400)
                self.assertEqual(p.client_inbounds(cid),set())
                apply.assert_not_called()
            self.assertEqual(send().status_code,200)
            self.assertEqual(apply.call_count,2)
            self.assertTrue(p.q("SELECT l2tp_pass FROM client_inbound WHERE inbound_id=?",(l2,),True)[0])
            self.assertIn("CERTIFICATE",p.q("SELECT ovpn_crt FROM client_inbound WHERE inbound_id=?",(ov,),True)[0])


    def test_modern_xray_configs(self):
        """Opt in with XRAY_TEST_BIN=/path/to/xray. Parse only, never start a proxy."""
        import json
        import os
        exe = os.environ.get("XRAY_TEST_BIN")
        if not exe:
            self.skipTest("Set XRAY_TEST_BIN to validate against a recent Xray core")
        p = self.p
        cases = [(proto, t) for proto in ("vless", "trojan")
                 for t in ("tcp", "ws", "xhttp", "httpupgrade", "grpc", "kcp", "reality")]
        cases += [("ss", method) for method in p.SS_METHODS]
        cid = p.x("INSERT INTO clients(name,token) VALUES('example','core-test')")
        client = p.q("SELECT * FROM clients WHERE id=?", (cid,), True)
        output = self.folder / "validate.json"
        for n, (proto, mode) in enumerate(cases):
            opts = dict(transport="tcp" if mode=="reality" else mode, tls_mode="self", sni="test.example",
                        host="test.example", security="reality" if mode=="reality" else "none" if mode=="kcp" else "tls",
                        max_ver="1.3", resume_tls=True, listen="::", v6only=True, tcpUserTimeout=5000,
                        tcpMptcp=True, tcpMaxSeg=1400, tcpKeepAliveInterval=15, tcpKeepAliveIdle=60,
                        request_headers="X-Example: good", heartbeatPeriod=10, scMaxEachPostBytes=1000000,
                        scMinPostsIntervalMs=30, scMaxBufferedPosts=20, serverMaxHeaderBytes=65536,
                        sniff_quic=0, sniff_domains="domain:example.org", sniff_ips="10.0.0.0/8,::1")
            if mode=="tcp":
                opts.update(fallback_dest="8080", fallback_rules=[dict(path="/app", dest=8081, xver=1)])
            if proto=="ss":
                opts["ss_method"] = mode
            if mode == "ws" or (proto == "ss" and mode == next(iter(p.SS_METHODS))):
                opts["exit"] = "warp"
            ib = self.xray_fixture(proto, 25200+n, **opts)
            p.add_or_update_link(cid, ib, {})
            ci = p.q("SELECT * FROM client_inbound WHERE inbound_id=?", (ib["id"],), True)
            with p.app.test_request_context("/"):
                configs = (p.xray_build(ib), p.vless_client_config(client, ci, ib, modern=True))
            for side, cfg in zip(("server", "client"), configs):
                with self.subTest(proto=proto, mode=mode, side=side):
                    output.write_text(json.dumps(cfg))
                    result = subprocess.run([exe, "run", "-test", "-c", str(output)],
                                            capture_output=True, text=True, timeout=10)
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            with self.subTest(proto=proto, mode=mode, side="tor-server"):
                options = dict(p.xcfg_of(ib), exit="tor:de")
                candidate = dict(ib, xcfg=json.dumps(options))
                cfg = p.xray_build(candidate)
                with patch.object(p, "xray_bin", return_value=exe):
                    code, out, err = p._check_local_xray(cfg, str(output))
                self.assertEqual(code, 0, out+err)
                self.assertEqual(json.loads(output.read_text()), cfg)
                self.assertEqual(cfg["outbounds"][0]["protocol"],"socks")

    def test_certificate_refresh_without_restart(self):
        p = self.p
        cert = self.folder / "new.pem"
        cert.write_text("not yet complete")
        with p.PanelServer("127.0.0.1", 0, p.app, (self.cert,self.key)) as server:
            original = server.ssl_context
            with patch.object(p,"_WEB_SERVER",server), patch.object(p,"tls_files",return_value=(str(cert),self.key)):
                with self.assertLogs(p.log,"WARNING"):
                    p.check_cert()
                self.assertIs(server.ssl_context,original)
                cert.write_bytes(Path(self.cert).read_bytes())
                p.check_cert()
                self.assertIsNot(server.ssl_context,original)
                good = server.ssl_context
                p.check_cert()
                self.assertIs(server.ssl_context,good)

    def test_arvan_multi_host_subscriptions(self):
        import json
        import os
        from urllib.parse import urlsplit, parse_qs
        p = self.p
        cid = p.x("INSERT INTO clients(name,token) VALUES('cdn','cdn-test')")
        cli = p.app.test_client()
        exe = os.environ.get("XRAY_TEST_BIN")
        for idx, t in enumerate(("ws", "xhttp", "grpc", "httpupgrade")):
            ib = self.xray_fixture("trojan" if idx % 2 else "vless", 25500+idx, security="tls",
                                   transport=t, tls_mode="files", tls_cert=self.cert, tls_key=self.key,
                                   arvan_hosts="a.example.com, B.example.com\na.example.com",
                                   service_name="test", path="/connect", custom_sub=1)
            p.add_or_update_link(cid, ib, {})
            cfg = p.xray_build(ib)
            self.assertNotIn("b.example.com", json.dumps(cfg))
            if exe:
                path = self.folder/"cdn.json"
                path.write_text(json.dumps(cfg))
                subprocess.run([exe, "run", "-test", "-c", str(path)], capture_output=True, check=True)
        data = cli.get("/sub/cdn-test?format=json").get_json()
        self.assertEqual(len(data), 8)
        for i, row in enumerate(data):
            u = urlsplit(row["uri"])
            target = ("a.example.com", "b.example.com")[i % 2]
            self.assertEqual((u.hostname, u.port), (target, 443))
            args = parse_qs(u.query)
            self.assertEqual(args["sni"], [target])
            self.assertEqual(args["authority" if args["type"] == ["grpc"] else "host"], [target])
            self.assertNotIn("allowInsecure", args)
        custom = cli.get("/sub/cdn-test/custom?format=flat").get_json()
        self.assertEqual(len(custom), 8)
        for i, cfg in enumerate(custom):
            self.assertEqual(cfg["outbounds"][0]["streamSettings"]["tlsSettings"]["serverName"],
                             ("a.example.com", "b.example.com")[i % 2])
            if exe:
                path.write_text(json.dumps(cfg))
                subprocess.run([exe, "run", "-test", "-c", str(path)], capture_output=True, check=True)
        self.assertEqual(len(p.q("SELECT * FROM client_inbound WHERE client_id=?", (cid,))), 4)
        self.assertIn(b"b.example.com", cli.get("/sub/cdn-test?format=html").data)

    def test_arvan_validation(self):
        p = self.p
        for domain in ("localhost", "1.1.1.1", "http://example.com", "bad.example:443","*.example.com"):
            with self.assertRaises(p.Err):
                p.arvan_domain(domain)
        with self.assertRaises(p.Err):
            self.xray_fixture("vless", 25550, security="none", transport="ws", arvan_hosts="a.example.com")
        with self.assertRaises(p.Err):
            p.arvan_hosts(",".join(str(i)+".example.com" for i in range(9)))

    def test_arvan_update_existing_subscription(self):
        import json
        p = self.p
        cid = p.x("INSERT INTO clients(name,token) VALUES('cdn2','cdn-existing')")
        ib = self.xray_fixture("vless", 25551, security="tls", transport="ws", tls_mode="files",
                               tls_cert=self.cert, tls_key=self.key, arvan_hosts="a.example.com,b.example.com")
        p.add_or_update_link(cid, ib, {})
        cl = p.app.test_client()
        uri = "/sub/cdn-existing?format=raw"
        self.assertEqual(cl.get(uri).data.count(b"vless://"), 2)
        obj = p.parse_inbound(dict(name=ib["name"], proto="vless", port=ib["port"],
                                   xcfg={"arvan_hosts":"c.example.com"}), ib)
        self.assertEqual(json.loads(obj["xcfg"])["arvan_hosts"],"c.example.com")
        p.x("UPDATE inbounds SET xcfg=? WHERE id=?", (obj["xcfg"],ib["id"]))
        data = cl.get(uri).data
        self.assertIn(b"@c.example.com:443", data)
        self.assertNotIn(b"@b.example.com", data)
        self.assertEqual(data.count(b"vless://"),1)
        p.x("UPDATE inbounds SET exclude_sub=1 WHERE id=?", (ib["id"],))
        self.assertEqual(cl.get(uri).data,b"")

    def test_arvan_reject_bad_key(self):
        with self.assertRaises(self.p.Err):
            self.xray_fixture("trojan", 25552, security="tls", transport="ws", tls_mode="files",
                              tls_cert=self.cert, tls_key=self.cert, arvan_hosts="test.example.com")
