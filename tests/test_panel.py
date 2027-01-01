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
        with patch.object(p.urllib.request, "urlopen", return_value=io.BytesIO(b"1.2.1\n")):
            p.check_update()
            self.assertTrue(p.update_info()["available"])
