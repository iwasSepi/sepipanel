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
            self.assertTrue(result["ok"])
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
