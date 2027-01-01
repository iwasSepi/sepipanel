#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
SepiPanel — پنل مدیریت WireGuard (تک‌فایل)
  • اینباند = یک اینترفیس وایرگارد (wg0, wg1, ...) با تمام تنظیمات
  • کلاینت = یک کاربر که می‌تواند عضو چند اینباند باشد (هر اینباند آی‌پی جدا)
  • لینک ساب برای هر کلاینت (base64 / raw / conf / json / صفحه وب با QR)
  • حجم، تاریخ انقضا، آمار ترافیک، آنلاین بودن، غیرفعال‌سازی خودکار

نصب (Ubuntu/Debian، با root):
    apt update && apt install -y wireguard wireguard-tools iptables iproute2 python3-pip
    pip3 install flask qrcode      # اگر خطای externally-managed دیدید: --break-system-packages
    python3 sepipanel.py
اجرا دائمی با systemd: انتهای همین فایل را ببینید.

اگر می‌خواهید اینباند AmneziaWG (مبهم‌سازی ضد DPI) داشته باشید، علاوه بر موارد بالا:
    add-apt-repository -y ppa:amnezia/ppa && apt install -y amneziawg amneziawg-tools
پورت/دامنه/HTTPS/مسیر مخفی/رمز را از تب «تنظیمات» عوض کنید. اگر قفل شدید:  python3 sepipanel.py --reset
"""
import uuid, urllib.request, zipfile, tempfile, string, os, re, io, sys, json, time, html, base64, secrets, sqlite3, hmac, hashlib, shutil, socket, ssl, ipaddress, subprocess, threading, logging, collections, platform, shlex
from urllib.parse import quote, urlsplit
import http.client
from contextlib import contextmanager
from decimal import Decimal, InvalidOperation
from functools import wraps
from werkzeug.serving import ThreadedWSGIServer, WSGIRequestHandler

from flask import Flask, request, jsonify, session, Response, abort, g

try:
    import qrcode, qrcode.image.svg
except Exception:  # QR اختیاری است
    qrcode = None

# ============================ تنظیمات (هاردکد) ============================
PANEL_HOST     = "0.0.0.0"
PANEL_PORT     = 8080
ADMIN_USER     = "admin"
ADMIN_PASS     = "ChangeMe-123"          # حتماً عوض کنید
WG_DIR         = "/etc/wireguard"
AWG_DIR        = "/etc/amnezia/amneziawg"   # اینباندهای AmneziaWG
DB_PATH        = os.path.join(os.path.dirname(os.path.abspath(__file__)), "sepipanel.db")
STATS_INTERVAL = 15                      # ثانیه
PUBLIC_URL     = ""                      # مثلا https://panel.example.com ؛ خالی = خودکار
PANEL_VERSION  = "1.9.0"                 # با هر ریلیز جدید در گیت‌هاب این عدد را بالا ببرید (و تگ ریلیز را v1.0.1 بزنید)
DEFAULT_REPO   = "iwasSepi/sepipanel"
# ==========================================================================

logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
log = logging.getLogger("sepipanel")

# ------------------------------ X25519 (بدون وابستگی) ------------------------------
_P = 2 ** 255 - 19
_BASE = (9).to_bytes(32, "little")


def x25519(k: bytes, u: bytes) -> bytes:
    k = bytearray(k); k[0] &= 248; k[31] &= 127; k[31] |= 64
    k = int.from_bytes(k, "little")
    x1 = int.from_bytes(u, "little") & ((1 << 255) - 1)
    x2, z2, x3, z3, swap = 1, 0, x1, 1, 0
    for t in range(254, -1, -1):
        kt = (k >> t) & 1
        swap ^= kt
        if swap:
            x2, x3 = x3, x2; z2, z3 = z3, z2
        swap = kt
        A = (x2 + z2) % _P; AA = A * A % _P
        B = (x2 - z2) % _P; BB = B * B % _P
        E = (AA - BB) % _P
        C = (x3 + z3) % _P; D = (x3 - z3) % _P
        DA = D * A % _P; CB = C * B % _P
        x3 = (DA + CB) ** 2 % _P
        z3 = x1 * ((DA - CB) ** 2) % _P
        x2 = AA * BB % _P
        z2 = E * (AA + 121665 * E) % _P
    if swap:
        x2, x3 = x3, x2; z2, z3 = z3, z2
    return (x2 * pow(z2, _P - 2, _P) % _P).to_bytes(32, "little")


def gen_private():
    k = bytearray(os.urandom(32)); k[0] &= 248; k[31] &= 127; k[31] |= 64
    return base64.b64encode(bytes(k)).decode()


def pub_from_private(priv):
    return base64.b64encode(x25519(base64.b64decode(priv), _BASE)).decode()


def gen_psk():
    return base64.b64encode(os.urandom(32)).decode()


def check_key(k, label="کلید"):
    try:
        if len(base64.b64decode(k, validate=True)) == 32:
            return k
    except Exception:
        pass
    raise Err(f"{label} نامعتبر است (باید base64 و ۳۲ بایت باشد)")


# ------------------------------ دیتابیس ------------------------------
LOCK = threading.RLock()
APPLY_LOCK = threading.RLock()
_db = sqlite3.connect(DB_PATH, check_same_thread=False, isolation_level=None)
_db.row_factory = sqlite3.Row
_db.execute("PRAGMA foreign_keys=ON")
_db.executescript("""
CREATE TABLE IF NOT EXISTS inbounds(
  id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT UNIQUE NOT NULL, remark TEXT DEFAULT '',
  enabled INTEGER DEFAULT 1, port INTEGER NOT NULL, private_key TEXT, public_key TEXT,
  address4 TEXT NOT NULL, address6 TEXT DEFAULT '', endpoint TEXT DEFAULT '', endpoint_port INTEGER DEFAULT 0,
  dns TEXT DEFAULT '', mtu INTEGER DEFAULT 0, table_ TEXT DEFAULT '', fwmark TEXT DEFAULT '',
  pre_up TEXT DEFAULT '', post_up TEXT DEFAULT '', pre_down TEXT DEFAULT '', post_down TEXT DEFAULT '',
  auto_rules INTEGER DEFAULT 1, nat_iface TEXT DEFAULT '', use_psk INTEGER DEFAULT 1,
  client_allowed_ips TEXT DEFAULT '0.0.0.0/0, ::/0', client_keepalive INTEGER DEFAULT 25,
  client_mtu INTEGER DEFAULT 0, created INTEGER);
CREATE TABLE IF NOT EXISTS client_groups(
  id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT UNIQUE COLLATE NOCASE NOT NULL,
  revision INTEGER NOT NULL DEFAULT 1);
CREATE TABLE IF NOT EXISTS group_inbounds(
  group_id INTEGER NOT NULL REFERENCES client_groups(id) ON DELETE CASCADE,
  inbound_id INTEGER NOT NULL REFERENCES inbounds(id) ON DELETE RESTRICT,
  PRIMARY KEY(group_id,inbound_id));
CREATE INDEX IF NOT EXISTS ix_group_inbounds ON group_inbounds(inbound_id);
CREATE TABLE IF NOT EXISTS clients(
  id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT NOT NULL, token TEXT UNIQUE NOT NULL,
  enabled INTEGER DEFAULT 1, reason TEXT DEFAULT '', private_key TEXT, public_key TEXT,
  limit_bytes INTEGER DEFAULT 0, up_bytes INTEGER DEFAULT 0, down_bytes INTEGER DEFAULT 0,
  expiry INTEGER DEFAULT 0, note TEXT DEFAULT '', created INTEGER, last_seen INTEGER DEFAULT 0);
CREATE TABLE IF NOT EXISTS client_inbound(
  client_id INTEGER NOT NULL REFERENCES clients(id) ON DELETE CASCADE,
  inbound_id INTEGER NOT NULL REFERENCES inbounds(id) ON DELETE CASCADE,
  ip4 TEXT, ip6 TEXT DEFAULT '', psk TEXT DEFAULT '', allowed_ips TEXT DEFAULT '',
  keepalive INTEGER DEFAULT -1, dns TEXT DEFAULT '', mtu INTEGER DEFAULT 0, extra_allowed TEXT DEFAULT '',
  last_rx INTEGER DEFAULT 0, last_tx INTEGER DEFAULT 0, last_hs INTEGER DEFAULT 0, endpoint TEXT DEFAULT '',
  PRIMARY KEY(client_id, inbound_id));
CREATE TABLE IF NOT EXISTS admins(
  id INTEGER PRIMARY KEY AUTOINCREMENT, username TEXT UNIQUE NOT NULL, pass_hash TEXT NOT NULL,
  name TEXT DEFAULT '', note TEXT DEFAULT '', enabled INTEGER DEFAULT 1,
  limit_bytes INTEGER DEFAULT 0, used_bytes INTEGER DEFAULT 0, expiry INTEGER DEFAULT 0,
  ver TEXT DEFAULT '', created INTEGER, last_login INTEGER DEFAULT 0);
CREATE TABLE IF NOT EXISTS settings(k TEXT PRIMARY KEY, v TEXT);
CREATE TABLE IF NOT EXISTS nodes(
  id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT UNIQUE NOT NULL, address TEXT NOT NULL, ssh_port INTEGER DEFAULT 22,
  ssh_user TEXT DEFAULT 'root', xray_bin TEXT DEFAULT '/usr/local/bin/xray', xray_ver TEXT DEFAULT '', note TEXT DEFAULT '', created INTEGER);
""")


def ensure_cols(table, cols):
    have = {r["name"] for r in _db.execute(f"PRAGMA table_info({table})")}
    for c, d in cols.items():
        if c not in have:
            _db.execute(f"ALTER TABLE {table} ADD COLUMN {c} {d}")


ensure_cols("inbounds", {"obf": "TEXT DEFAULT ''", "exclude_sub": "INTEGER DEFAULT 0",
                         "proto": "TEXT DEFAULT 'wg'", "psk": "TEXT DEFAULT ''",
                         "ovpn": "TEXT DEFAULT ''", "pki": "TEXT DEFAULT ''", "xcfg": "TEXT DEFAULT ''",
                         "node_id": "INTEGER DEFAULT 0"})
ensure_cols("client_inbound", {"l2tp_user": "TEXT DEFAULT ''", "l2tp_pass": "TEXT DEFAULT ''",
                               "ovpn_cn": "TEXT DEFAULT ''", "ovpn_crt": "TEXT DEFAULT ''", "ovpn_key": "TEXT DEFAULT ''",
                               "vuuid": "TEXT DEFAULT ''"})
ensure_cols("clients", {"group_id":"INTEGER REFERENCES client_groups(id) ON DELETE RESTRICT"})
_db.execute("CREATE INDEX IF NOT EXISTS ix_group_clients ON clients(group_id)")
ensure_cols("clients", {"reset_period": "TEXT DEFAULT ''", "last_reset": "INTEGER DEFAULT 0", "owner_id": "INTEGER DEFAULT 0", "ext_id": "TEXT DEFAULT ''"})
_db.execute("""CREATE TABLE IF NOT EXISTS api_keys(
  id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT, key_hash TEXT UNIQUE, prefix TEXT, admin_id INTEGER DEFAULT 0,
  enabled INTEGER DEFAULT 1, created INTEGER, last_used INTEGER DEFAULT 0)""")
ensure_cols("api_keys", {"limit_bytes": "INTEGER DEFAULT 0", "used_bytes": "INTEGER DEFAULT 0", "expiry": "INTEGER DEFAULT 0"})
ensure_cols("clients", {"max_users": "INTEGER DEFAULT 0"})       # حداکثر کاربر همزمان (۰ = نامحدود)
ensure_cols("clients", {"key_id": "INTEGER DEFAULT 0"})       # کلید API که این کلاینت را ساخته (0 = از پنل)
try:
    _db.execute("CREATE UNIQUE INDEX IF NOT EXISTS ux_clients_ext ON clients(owner_id, ext_id) WHERE ext_id!=''")
except Exception:
    pass
try:
    os.chmod(DB_PATH, 0o600)
except OSError:
    pass


_db.execute("CREATE INDEX IF NOT EXISTS ix_links_inbound ON client_inbound(inbound_id, client_id)")
_db.execute("CREATE INDEX IF NOT EXISTS ix_clients_key ON clients(key_id)")


@contextmanager
def transaction():
    """Only local writes. Keep service operations and certificate signing outside the lock."""
    with LOCK:
        _db.execute("BEGIN IMMEDIATE")
        try:
            yield
            _db.commit()
        except BaseException:
            _db.rollback()
            raise


_db.executescript("""
CREATE TABLE IF NOT EXISTS xray_ports(
  inbound_id INTEGER PRIMARY KEY REFERENCES inbounds(id) ON DELETE CASCADE,
  node_id INTEGER NOT NULL, port INTEGER NOT NULL, UNIQUE(node_id,port));
CREATE TABLE IF NOT EXISTS panel_events(
  id INTEGER PRIMARY KEY AUTOINCREMENT, ts INTEGER NOT NULL, category TEXT NOT NULL,
  subject INTEGER NOT NULL, code TEXT NOT NULL, severity TEXT NOT NULL, pending INTEGER DEFAULT 0);
""")


def q(sql, a=(), one=False):
    with LOCK:
        rows = _db.execute(sql, a).fetchall()
    return (rows[0] if rows else None) if one else rows


def x(sql, a=()):
    with LOCK:
        return _db.execute(sql, a).lastrowid


def setting(k, d=""):
    r = q("SELECT v FROM settings WHERE k=?", (k,), True)
    return r["v"] if r else d


def set_setting(k, v):
    x("INSERT INTO settings(k,v) VALUES(?,?) ON CONFLICT(k) DO UPDATE SET v=excluded.v", (k, str(v)))


# ------------------------------ ابزارها ------------------------------
class Err(Exception):
    pass


def now():
    return int(time.time())


def oneline(s):
    return re.sub(r"[\r\n]+", " ", str(s or "")).strip()


def num(v, d=0, lo=None, hi=None, label="مقدار"):
    if v is None or v == "":
        return d
    try:
        value = Decimal(str(v))
        if not value.is_finite() or not -2**63 <= value < 2**63 or value != value.to_integral_value():
            raise ValueError
        n = int(value)
    except Exception:
        raise Err(f"{label} نامعتبر است")
    if (lo is not None and n < lo) or (hi is not None and n > hi):
        raise Err(f"{label} خارج از محدوده مجاز است")
    return n


def run(cmd, inp=None, timeout=40):
    try:
        p = subprocess.run(cmd, input=inp, capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout, p.stderr
    except FileNotFoundError:
        return 127, "", f"{cmd[0]} پیدا نشد"
    except Exception as e:
        return 1, "", str(e)


def clean_list(s):
    return ", ".join(p.strip() for p in re.split(r"[,\s]+", str(s or "")) if p.strip())


def check_cidrs(s, label):
    s = clean_list(s)
    for p in filter(None, s.split(", ")):
        try:
            ipaddress.ip_network(p, strict=False)
        except Exception:
            raise Err(f"{label}: «{p}» معتبر نیست")
    return s


def check_dns(s):
    s = clean_list(s)
    for p in filter(None, s.split(", ")):
        if not re.fullmatch(r"[A-Za-z0-9.:\-_]+", p):
            raise Err(f"DNS «{p}» معتبر نیست")
    return s


def lines(s):
    return [l.strip() for l in str(s or "").splitlines() if l.strip()]


def detect_iface():
    rc, o, _ = run(["ip", "route", "get", "1.1.1.1"])
    m = re.search(r"\bdev (\S+)", o or "")
    return m.group(1) if m else "eth0"


def obf_of(ib):
    try:
        value = json.loads(ib["obf"]) if ib["obf"] else {}
        return value if isinstance(value,dict) else {}
    except Exception:
        return {}


def is_awg(ib):
    return bool(ib["obf"])


def is_l2tp(ib):
    try:
        return ib["proto"] == "l2tp"
    except (KeyError, IndexError):
        return False


def is_vless(ib):
    """اینباندهای مبتنی بر Xray (VLESS و Shadowsocks و Trojan) — همه‌ی منطق اجرا/آمار/نود مشترک است"""
    try:
        return ib["proto"] in ("vless", "ss", "trojan")
    except (KeyError, IndexError):
        return False


def is_ss(ib):
    try:
        return ib["proto"] == "ss"
    except (KeyError, IndexError):
        return False


def is_trojan(ib):
    try:
        return ib["proto"] == "trojan"
    except (KeyError, IndexError):
        return False


def is_ovpn(ib):
    try:
        return ib["proto"] == "ovpn"
    except (KeyError, IndexError):
        return False


def ib_node(ib):
    """id نودی که اینباند روی آن است؛ ۰ = همین سرور (پنل)"""
    try:
        return int(ib["node_id"] or 0)
    except (KeyError, IndexError, TypeError, ValueError):
        return 0


def rand_secret(n=12):
    a = string.ascii_letters + string.digits
    return "".join(secrets.choice(a) for _ in range(n))


def tools(ib):
    return ("awg", "awg-quick") if is_awg(ib) else ("wg", "wg-quick")


def conf_path(ib):
    return os.path.join(AWG_DIR if is_awg(ib) else WG_DIR, f"{ib['name']}.conf")


def svc(ib):
    return f"{tools(ib)[1]}@{ib['name']}"


def _free_addresses(net, used, skip):
    for i, h in enumerate(net.hosts()):
        if i > 70000:
            break
        s = str(h)
        if s != skip and s not in used:
            yield s
    raise Err("ساب‌نت پر شده است")


def alloc(net, used, skip):
    return next(_free_addresses(net,used,skip))


# ------------------------------ AmneziaWG ------------------------------
OBF_ORDER = ["jc", "jmin", "jmax", "s1", "s2", "s3", "s4", "h1", "h2", "h3", "h4", "i1", "i2", "i3", "i4", "i5",
             "hpk", "cpa", "rekey_after", "rekey_timeout", "reject_after", "keepalive_timeout", "max_hs"]
OBF_NAME = dict(jc="Jc", jmin="Jmin", jmax="Jmax", s1="S1", s2="S2", s3="S3", s4="S4", h1="H1", h2="H2", h3="H3",
                h4="H4", i1="I1", i2="I2", i3="I3", i4="I4", i5="I5", hpk="HeaderProtectionKey",
                cpa="ContentPaddingAddition", rekey_after="RekeyAfterTime", rekey_timeout="RekeyTimeout",
                reject_after="RejectAfterTime", keepalive_timeout="KeepaliveTimeout", max_hs="MaxHandshakeAttempts")
CPS_RE = re.compile(r"(<(b 0x([0-9a-fA-F]{2})+|r \d+|rc \d+|rd \d+|t|c)>)+")
OBF_RANGES = ["cpa", "rekey_after", "rekey_timeout", "reject_after", "keepalive_timeout", "max_hs"]


def obf_lines(ib):
    o = obf_of(ib)
    return [(OBF_NAME[k], o[k]) for k in OBF_ORDER if o.get(k)]


def gen_obf(ver="3"):
    """ver 1 = AWG 1.x | 2 = AWG 2.0 (S3/S4, بازه H، I1) | 3 = AWG 3.x کامل (Header Protection + padding + تایمرها)"""
    r = secrets.SystemRandom()
    jmin = r.randint(8, 80)
    s1, s2 = r.randint(15, 120), r.randint(15, 120)
    while s1 + 56 == s2:
        s2 = r.randint(15, 120)
    o = dict(jc=r.randint(4, 10), jmin=jmin, jmax=min(1280, jmin + r.randint(60, 260)), s1=s1, s2=s2)
    q4 = (2 ** 32 - 10) // 4
    bases = [5 + i * q4 + r.randint(0, q4 - 600000) for i in range(4)]
    r.shuffle(bases)
    if ver == "1":
        for i, b in enumerate(bases):
            o[f"h{i + 1}"] = str(b)
        return {k: str(v) for k, v in o.items()}
    o.update(s3=r.randint(15, 60), s4=r.randint(15, 60), i1=f"<r {r.randint(60, 140)}>")
    if ver == "3":
        # طبق مستندات Amnezia با Header Protection بهتر است H1-H4 مقدار استاندارد 1..4 بماند
        for i in range(4):
            o[f"h{i + 1}"] = str(i + 1)
        o["hpk"] = gen_psk()
        lo = r.randint(8, 20); o["cpa"] = f"{lo}-{lo + r.randint(10, 30)}"
        lo = r.randint(100, 115); o["rekey_after"] = f"{lo}-{lo + r.randint(5, 15)}"
        lo = r.randint(3, 4); o["rekey_timeout"] = f"{lo}-{lo + r.randint(1, 3)}"
        lo = r.randint(165, 175); o["reject_after"] = f"{lo}-{lo + r.randint(20, 70)}"
        lo = r.randint(10, 13); o["keepalive_timeout"] = f"{lo}-{lo + r.randint(3, 8)}"
        lo = r.randint(15, 18); o["max_hs"] = f"{lo}-{lo + r.randint(3, 6)}"
    else:
        for i, b in enumerate(bases):
            o[f"h{i + 1}"] = f"{b}-{b + r.randint(1000, 500000)}"
    return {k: str(v) for k, v in o.items()}


def _range(v, label, lo, hi):
    v = str(v or "").strip().replace(" ", "")
    if not v:
        return "", None
    m = re.fullmatch(r"(\d+)(?:-(\d+))?", v)
    if not m:
        raise Err(f"{label}: باید عدد یا بازه low-high باشد")
    a = int(m.group(1)); b = int(m.group(2) or a)
    if a > b or a < lo or b > hi:
        raise Err(f"{label}: مقدار باید بین {lo} و {hi} باشد و low ≤ high")
    return v, (a, b)


def parse_obf(d):
    d = {k: ("" if d.get(k) is None else str(d.get(k)).strip()) for k in OBF_ORDER}
    core = ["jc", "jmin", "jmax", "s1", "s2", "h1", "h2", "h3", "h4"]
    if any(not d[k] for k in core):          # پارامترهای اصلی خالی → خودکار ساخته شود
        g = gen_obf("1")
        for k in core:
            d[k] = d[k] or g[k]
    o = {}
    jc = num(d["jc"], 0, 1, 128, "Jc"); jmin = num(d["jmin"], 0, 0, 1280, "Jmin"); jmax = num(d["jmax"], 0, 1, 1280, "Jmax")
    if jmin >= jmax:
        raise Err("Jmin باید کوچکتر از Jmax باشد")
    s1 = num(d["s1"], 0, 0, 1132, "S1"); s2 = num(d["s2"], 0, 0, 1188, "S2")
    if s1 + 56 == s2:
        raise Err("S1 + 56 نباید با S2 برابر باشد")
    o.update(jc=str(jc), jmin=str(jmin), jmax=str(jmax), s1=str(s1), s2=str(s2))
    for k in ("s3", "s4"):
        if d[k]:
            o[k] = str(num(d[k], 0, 0, 1280, k.upper()))
    spans = []
    for k in ("h1", "h2", "h3", "h4"):
        v, sp = _range(d[k], k.upper(), 1, 2 ** 32 - 1)
        o[k] = v; spans.append(sp)
    spans.sort()
    for a, b in zip(spans, spans[1:]):
        if b[0] <= a[1]:
            raise Err("بازه‌های H1 تا H4 باید از هم جدا باشند و هم‌پوشانی نداشته باشند")
    for k in ("i1", "i2", "i3", "i4", "i5"):
        if d[k]:
            if not CPS_RE.fullmatch(d[k]):
                raise Err(f"{k.upper()}: فرمت بسته امضا نامعتبر است (مثال <r 100> یا <b 0xAABB><r 50><t>)")
            o[k] = d[k]
    if d["hpk"]:
        o["hpk"] = check_key(d["hpk"], "HeaderProtectionKey")
        for k in ("s1", "s2", "s3", "s4"):
            if int(o.get(k, 0)) < 12:
                raise Err("با HeaderProtectionKey همه‌ی S1 تا S4 باید حداقل ۱۲ باشند")
    for k in OBF_RANGES:
        v, _ = _range(d[k], OBF_NAME[k], 0, 65535)
        if v:
            o[k] = v
    return o


# ------------------------------ اینباند: اعتبارسنجی ------------------------------
IB_COLS = ["name", "remark", "port", "private_key", "public_key", "address4", "address6", "endpoint",
           "endpoint_port", "dns", "mtu", "table_", "fwmark", "pre_up", "post_up", "pre_down", "post_down",
           "auto_rules", "nat_iface", "use_psk", "client_allowed_ips", "client_keepalive", "client_mtu", "obf", "exclude_sub",
           "proto", "psk", "ovpn", "pki", "xcfg", "node_id"]


def inbound_defaults():
    names = {r["name"] for r in q("SELECT name FROM inbounds")}
    ports = {r["port"] for r in q("SELECT port FROM inbounds")}
    nets = [r["address4"].rsplit(".", 1)[0] for r in q("SELECT address4 FROM inbounds")]
    i = 0
    while f"wg{i}" in names:
        i += 1
    port = 51820
    while port in ports:
        port += 1
    n = 8
    while f"10.{n}.0" in nets:
        n += 1
    return dict(name=f"wg{i}", remark="", port=port, address4=f"10.{n}.0.1/24", address6="", private_key="",
                endpoint="", endpoint_port=0, dns="1.1.1.1, 1.0.0.1", mtu=1420, client_mtu=0,
                client_allowed_ips="0.0.0.0/0, ::/0", client_keepalive=25, use_psk=1, table_="", fwmark="",
                auto_rules=1, nat_iface="", pre_up="", post_up="", pre_down="", post_down="",
                address6_hint=f"fd42:42:{i}::1/64", exclude_sub=0, obf_enabled=0, obf={}, obf_ver="3",
                proto="wg", psk=secrets.token_urlsafe(9), ovpn=dict(OVPN_DEFAULT), ovpn_port=1194,
                xcfg=dict(XRAY_DEFAULT), xcfg_port=443, mt=dict(MT_DEFAULT))


OVPN_DIR, OVPN_RUN = "/etc/openvpn/server", "/run/openvpn-server"
OVPN_CIPHERS = ("AES-256-GCM", "AES-128-GCM", "CHACHA20-POLY1305", "AES-256-CBC", "AES-128-CBC")
OVPN_DEFAULT = dict(transport="udp", cipher="AES-256-GCM", keytype="ec", tlscrypt=1, redirect=1, routes="",
                    legacy=0, extra_server="", extra_client="")
OVPN_BLOCK = {"script-security", "up", "down", "plugin", "route-up", "route-pre-down", "ipchange", "learn-address",
              "auth-user-pass-verify", "client-connect", "client-disconnect", "tls-verify", "up-restart", "management",
              "config", "daemon", "log", "log-append", "writepid", "cd", "chroot", "setenv", "setenv-safe", "engine",
              "tmp-dir", "status", "client-config-dir", "ccd-exclusive", "dev", "dev-type", "port", "proto", "server",
              "ca", "cert", "key", "tls-crypt", "tls-auth", "dh", "remote", "client", "pull", "ifconfig-pool-persist"}


def ovpn_of(ib):
    try:
        o = json.loads(ib["ovpn"]) if ib["ovpn"] else {}
    except Exception:
        o = {}
    return {**OVPN_DEFAULT, **(o if isinstance(o,dict) else {})}


def pki_of(ib):
    try:
        value = json.loads(ib["pki"]) if ib["pki"] else {}
        return value if isinstance(value,dict) else {}
    except Exception:
        return {}


def _extra_lines(sv, label):
    out = []
    for ln in lines(sv):
        tok = ln.split()[0].lstrip("-").lower()
        if tok in OVPN_BLOCK or ln.startswith("<") or len(ln) > 300:
            raise Err(f"{label}: دستور «{tok}» مجاز نیست (توسط پنل مدیریت می‌شود یا ناامن است)")
        out.append(ln)
    return "\n".join(out)


def _ssl(args, timeout=90):
    rc, o, e = run(["openssl"] + args, timeout=timeout)
    if rc != 0:
        raise Err("openssl: " + ((e or o).strip()[-220:] or "خطا"))
    return o


def _newkey(kt):
    return ["-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1"] if kt == "ec" else ["-newkey", "rsa:2048"]


def ovpn_sign(pki, cn, server, kt):
    """گواهی تکی با CA اینباند؛ برمی‌گرداند (crt, key)"""
    if not shutil.which("openssl"):
        raise Err("openssl نصب نیست (apt install openssl)")
    with tempfile.TemporaryDirectory() as d:
        P = lambda n: os.path.join(d, n)
        for n, k in (("ca.crt", "ca_crt"), ("ca.key", "ca_key")):
            with open(P(n), "w") as f:
                f.write(pki[k])
        with open(P("ext"), "w") as f:
            f.write("basicConstraints=CA:FALSE\n" + ("keyUsage=digitalSignature,keyEncipherment,keyAgreement\nextendedKeyUsage=serverAuth\n"
                                                      if server else "keyUsage=digitalSignature\nextendedKeyUsage=clientAuth\n"))
        _ssl(["req", "-new"] + _newkey(kt) + ["-nodes", "-keyout", P("k"), "-out", P("r"), "-subj", f"/CN={cn}"])
        _ssl(["x509", "-req", "-in", P("r"), "-CA", P("ca.crt"), "-CAkey", P("ca.key"), "-set_serial", "0x" + secrets.token_hex(8),
              "-out", P("c"), "-days", "3650", "-sha256", "-extfile", P("ext")])
        return _read(P("c")), _read(P("k"))


def ovpn_make_pki(name, kt):
    if not shutil.which("openssl"):
        raise Err("openssl نصب نیست (apt install openssl)")
    with tempfile.TemporaryDirectory() as d:
        P = lambda n: os.path.join(d, n)
        _ssl(["req", "-x509"] + _newkey(kt) + ["-nodes", "-keyout", P("ca.key"), "-out", P("ca.crt"), "-days", "3650", "-sha256",
             "-subj", f"/CN=SepiPanel-CA-{name}", "-addext", "basicConstraints=critical,CA:TRUE",
             "-addext", "keyUsage=critical,keyCertSign,cRLSign"])
        pki = dict(ca_crt=_read(P("ca.crt")), ca_key=_read(P("ca.key")))
    pki["srv_crt"], pki["srv_key"] = ovpn_sign(pki, "server", True, kt)
    h = secrets.token_hex(256)
    pki["tc"] = "-----BEGIN OpenVPN Static key V1-----\n" + "\n".join(h[i:i + 32] for i in range(0, 512, 32)) \
                + "\n-----END OpenVPN Static key V1-----\n"
    return pki


def parse_ovpn(d, cur=None):
    cid = cur["id"] if cur else 0
    name = str(d.get("name", "")).strip()
    if not re.fullmatch(r"[A-Za-z0-9_=+.\-]{1,15}", name):
        raise Err("نام اینباند باید ۱ تا ۱۵ حرف انگلیسی/عدد/_ - . باشد")
    if q("SELECT 1 FROM inbounds WHERE name=? AND id!=?", (name, cid), True):
        raise Err("این نام قبلاً استفاده شده")
    port = num(d.get("port"), 0, 1, 65535, "پورت")
    if not port:
        raise Err("پورت لازم است")
    if q("SELECT 1 FROM inbounds WHERE port=? AND id!=? AND COALESCE(node_id,0)=0", (port, cid), True):
        raise Err("این پورت برای اینباند دیگری استفاده شده")
    if port in (500, 4500, 1701) and q("SELECT 1 FROM inbounds WHERE proto='l2tp'", (), True):
        raise Err("پورت‌های 500، 4500 و 1701 برای L2TP رزرو است")
    try:
        a4 = ipaddress.ip_interface(str(d.get("address4", "")).strip())
        assert a4.version == 4 and a4.network.prefixlen <= 29
    except Exception:
        raise Err("آدرس IPv4 نامعتبر است (مثال 10.10.0.1/24)")
    a4 = ipaddress.ip_interface(f"{a4.network.network_address + 1}/{a4.network.prefixlen}")   # سرور همیشه اولین آی‌پی ساب‌نت
    ov = d.get("ovpn") or {}
    old = ovpn_of(cur) if cur else dict(OVPN_DEFAULT)
    g = lambda k: ov.get(k, old.get(k))
    transport = str(g("transport") or "udp")
    if transport not in ("udp", "tcp"):
        raise Err("ترنسپورت باید udp یا tcp باشد")
    if transport == "tcp" and port in (RUN["port"], panel_cfg()["port"]):
        raise Err("پورت TCP برای پنل رزرو شده است")
    cipher = str(g("cipher") or "AES-256-GCM")
    if cipher not in OVPN_CIPHERS:
        raise Err("رمزنگاری نامعتبر است")
    kt = str(g("keytype") or "ec")
    if kt not in ("ec", "rsa"):
        raise Err("نوع کلید نامعتبر است")
    settings = dict(transport=transport, cipher=cipher, keytype=kt, tlscrypt=1 if g("tlscrypt") else 0,
                    redirect=1 if g("redirect") else 0, legacy=1 if g("legacy") else 0,
                    routes=check_cidrs(g("routes"), "مسیرهای اضافه"),
                    extra_server=_extra_lines(g("extra_server"), "دستورات سرور"),
                    extra_client=_extra_lines(g("extra_client"), "دستورات کلاینت"))
    ep = str(d.get("endpoint", "") or "").strip()
    if ep and not re.fullmatch(r"[A-Za-z0-9.\-:\[\]_]+", ep):
        raise Err("آدرس Endpoint نامعتبر است")
    mtu = num(d.get("mtu"), 0, 0, 1600, "MTU")
    if 0 < mtu < 576:
        raise Err("MTU باید حداقل ۵۷۶ باشد")
    nat = str(d.get("nat_iface", "") or "").strip()
    if nat and not re.fullmatch(r"[A-Za-z0-9_.\-]{1,15}", nat):
        raise Err("نام اینترفیس خروجی نامعتبر است")
    if cur and cur["pki"] and not d.get("regen_keys"):
        settings["keytype"] = old["keytype"]
        pki = cur["pki"]
    else:
        pki = json.dumps(ovpn_make_pki(name, kt))
    return dict(proto="ovpn", psk="", obf="", ovpn=json.dumps(settings), pki=pki, xcfg="",
                exclude_sub=1 if d.get("exclude_sub") else 0, name=name, remark=oneline(d.get("remark"))[:100],
                port=port, private_key="", public_key="", address4=str(a4), address6="", endpoint=ep,
                endpoint_port=num(d.get("endpoint_port"), 0, 0, 65535, "پورت Endpoint"), dns=check_dns(d.get("dns")),
                mtu=mtu, table_="", fwmark="", pre_up="", post_up="", pre_down="", post_down="",
                auto_rules=1 if d.get("auto_rules") else 0, nat_iface=nat, use_psk=0,
                client_allowed_ips="0.0.0.0/0, ::/0", client_keepalive=0, client_mtu=0)


def parse_l2tp(d, cur=None):
    cid = cur["id"] if cur else 0
    name = str(d.get("name", "")).strip()
    if not re.fullmatch(r"[A-Za-z0-9_=+.\-]{1,15}", name):
        raise Err("نام اینباند باید ۱ تا ۱۵ حرف انگلیسی/عدد/_ - . باشد")
    if q("SELECT 1 FROM inbounds WHERE name=? AND id!=?", (name, cid), True):
        raise Err("این نام قبلاً استفاده شده")
    if q("SELECT 1 FROM inbounds WHERE proto='l2tp' AND id!=?", (cid,), True):
        raise Err("فقط یک اینباند L2TP می‌توان ساخت (یک سرویس xl2tpd/IPsec روی سرور)؛ کلاینت‌های بیشتر را به همان اضافه کنید")
    for used in q("SELECT * FROM inbounds WHERE port IN (500,4500,1701) AND id!=? AND COALESCE(node_id,0)=0", (cid,)):
        if "udp" in ib_nets(used):
            raise Err(f"پورت UDP {used['port']} برای اینباند دیگری استفاده شده")
    try:
        a4 = ipaddress.ip_interface(str(d.get("address4", "")).strip())
        assert a4.version == 4 and a4.network.prefixlen <= 29
    except Exception:
        raise Err("آدرس IPv4 نامعتبر است (مثال 10.9.0.1/24)")
    psk = str(d.get("psk") or "").strip() or (cur["psk"] if cur and cur["psk"] else secrets.token_urlsafe(9))
    if not re.fullmatch(r"[A-Za-z0-9._\-+=@#%^*!~]{6,64}", psk):
        raise Err("کلید IPsec باید ۶ تا ۶۴ کاراکتر از حروف انگلیسی/عدد/نمادهای ._-+=@#%^*!~ باشد")
    ep = str(d.get("endpoint", "") or "").strip()
    if ep and not re.fullmatch(r"[A-Za-z0-9.\-:\[\]_]+", ep):
        raise Err("آدرس Endpoint نامعتبر است")
    mtu = num(d.get("mtu"), 0, 0, 1500, "MTU")
    if 0 < mtu < 576:
        raise Err("MTU باید حداقل ۵۷۶ باشد")
    nat = str(d.get("nat_iface", "") or "").strip()
    if nat and not re.fullmatch(r"[A-Za-z0-9_.\-]{1,15}", nat):
        raise Err("نام اینترفیس خروجی نامعتبر است")
    return dict(proto="l2tp", psk=psk, obf="", ovpn="", pki="", xcfg="", exclude_sub=1 if d.get("exclude_sub") else 0,
                name=name, remark=oneline(d.get("remark"))[:100], port=1701, private_key="", public_key="",
                address4=str(a4), address6="", endpoint=ep, endpoint_port=0, dns=check_dns(d.get("dns")),
                mtu=mtu, table_="", fwmark="", pre_up="", post_up="", pre_down="", post_down="",
                auto_rules=1 if d.get("auto_rules") else 0, nat_iface=nat, use_psk=0,
                client_allowed_ips="0.0.0.0/0, ::/0", client_keepalive=0, client_mtu=0)


def _ib_node(d, cur=None):
    """نود اینباند: در ساخت از فرم می‌آید، بعد از ساخت قابل تغییر نیست"""
    if cur is not None:
        return ib_node(cur)
    nid = num(d.get("node_id"), 0, 0, None, "نود")
    if nid and not q("SELECT 1 FROM nodes WHERE id=?", (nid,), True):
        raise Err("نود انتخاب‌شده پیدا نشد")
    return nid



# Telegram MTProto. Configuration only, protocol implementation stays upstream.
MT_DIR = "/opt/sepipanel-mt"
MT_UNIT = "/etc/systemd/system/sepipanel-mt@.service"
MT_REF = "bd5b03cd998eee5e916c5fcea8519d6d2c331d4d"
MT_SHA = "9ad37e6f86430eb973327d64605d6739890b4a4e2891fa72bc2f2ffb35d62e2d"
MT_DEFAULT = dict(access="personal", mode="secure", domain="", listen="0.0.0.0", dual=False,
                  prefer_ipv6=False, ad_tag="", max_tcp=0, handshake=10, connect=10,
                  keepalive=600, ack=300, read=60, proxy_protocol=False)


def is_mt(ib):
    return ib["proto"] == "mtproto"


def mt_of(ib):
    cfg = json.loads(ib["xcfg"] or "{}")
    if not isinstance(cfg, dict):
        raise Err("تنظیمات MTProto نامعتبر است")
    return {**MT_DEFAULT, **cfg}


def mt_shared(ib):
    return is_mt(ib) and mt_of(ib)["access"] == "shared"


def _mt_host(value, domain=False):
    host = str(value or "").strip().lower()
    if host.startswith("[") and host.endswith("]"):
        host = host[1:-1]
    if "%" not in host:
        try:
            addr = ipaddress.ip_address(host)
        except ValueError:
            pass
        else:
            if domain:
                raise Err("دامنهٔ TLS نباید IP باشد")
            return str(addr)
    if (len(host) > 253 or "." not in host or host.split(".")[-1].isdigit() or
            not all(re.fullmatch(r"[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?", label) for label in host.split("."))):
        raise Err("دامنه یا IP را بدون پروتکل، مسیر و پورت وارد کنید")
    return host


def parse_mt(d, cur=None):
    if num(d.get("node_id"),0):
        raise Err("MTProto روی سرور اصلی نصب می‌شود")
    name = str(d.get("name","")).strip()
    if not re.fullmatch(r"[a-zA-Z0-9_.-]{1,15}", name):
        raise Err("نام اینباند باید ۱ تا ۱۵ حرف انگلیسی، عدد، خط تیره، نقطه یا زیرخط باشد")
    iid = cur["id"] if cur else 0
    if q("SELECT 1 FROM inbounds WHERE name=? AND id!=?",(name,iid),True):
        raise Err("نام اینباند تکراری است")
    port = num(d.get("port"),443,1,65535,"پورت")
    if (port in (panel_cfg()["port"], RUN["port"]) or tor_port_clash(port)
            or any("tcp" in ib_nets(r) for r in q(
                "SELECT * FROM inbounds WHERE port=? AND id!=? AND COALESCE(node_id,0)=0",(port,iid)))):
        raise Err("پورت TCP قبلاً رزرو شده است")
    ep = str(d.get("endpoint") or "").strip()
    if ep:
        ep = _mt_host(ep)
    raw = d.get("mt", {})
    if not isinstance(raw,dict) or set(raw)-set(MT_DEFAULT)-{"secret","rotate"}:
        raise Err("گزینهٔ نامعتبر در تنظیمات MTProto")
    old = mt_of(cur) if cur else MT_DEFAULT
    m = {**old, **{k:v for k,v in raw.items() if k in MT_DEFAULT}}
    if m["access"] not in ("personal","shared") or (cur and old["access"] != m["access"]):
        raise Err("نوع دسترسی پس از ساخت قابل تغییر نیست")
    if m["mode"] not in ("classic","secure","tls"):
        raise Err("حالت MTProto نامعتبر است")
    m["domain"] = _mt_host(m["domain"],True) if m["mode"]=="tls" else ""
    if len(m["domain"])>180:
        raise Err("نام دامنهٔ TLS بیش از حد طولانی است")
    try:
        m["listen"] = str(ipaddress.ip_address(str(m["listen"]).strip()))
        if "%" in m["listen"]:
            raise ValueError
    except ValueError:
        raise Err("آدرس گوش‌دادن باید IPv4 یا IPv6 معتبر باشد")
    for field in ("dual","prefer_ipv6","proxy_protocol","rotate"):
        if type(raw.get(field,False)) is not bool:
            raise Err("مقدار کلیدهای MTProto باید روشن یا خاموش باشد")
    if m["dual"] and m["listen"] != "0.0.0.0":
        raise Err("برای دو پشته، آدرس گوش‌دادن را 0.0.0.0 بگذارید")
    if m["proxy_protocol"] and not ipaddress.ip_address(m["listen"]).is_loopback:
        raise Err("برای PROXY Protocol فقط 127.0.0.1 یا ::1 را انتخاب کنید")
    m["ad_tag"] = str(m["ad_tag"] or "").strip().lower()
    if m["ad_tag"] and not re.fullmatch("[0-9a-f]{32}",m["ad_tag"]):
        raise Err("تگ اسپانسر باید ۳۲ رقم هگز باشد")
    for key,low,high in (("max_tcp",0,100000),("handshake",3,60),("connect",2,60),
                         ("keepalive",15,7200),("ack",10,3600),("read",10,3600)):
        m[key] = num(m[key],MT_DEFAULT[key],low,high,key)
    secret = str(raw.get("secret") or "").strip().lower()
    if m["access"]=="shared":
        if secret and raw.get("rotate"):
            raise Err("یا کلید خود را وارد کنید یا تولید خودکار را انتخاب کنید")
        if secret and (not re.fullmatch("[0-9a-f]{32}",secret) or len(set(secret))<2):
            raise Err("Secret پایه باید ۳۲ رقم هگز تصادفی بدون پیشوند باشد")
        if not secret:
            secret = cur["private_key"] if cur and not raw.get("rotate") else secrets.token_hex(16)
    elif secret or raw.get("rotate"):
        raise Err("کلید اختصاصی برای هر کلاینت جداگانه صادر می‌شود")
    return dict(proto="mtproto", name=name, remark=oneline(d.get("remark"))[:100], port=port,
                endpoint=ep,endpoint_port=num(d.get("endpoint_port"),0,0,65535,"پورت عمومی"),
                auto_rules=int(bool(d.get("auto_rules"))),exclude_sub=int(bool(d.get("exclude_sub"))),
                xcfg=json.dumps(m,sort_keys=True),private_key=secret,public_key="",address4="",address6="",
                dns="",mtu=0,table_="",fwmark="",pre_up="",post_up="",pre_down="",post_down="",
                nat_iface="",use_psk=0,client_allowed_ips="",client_keepalive=0,client_mtu=0,
                obf="",psk="",ovpn="",pki="")


def mt_links(ib, secret):
    m = mt_of(ib)
    if not re.fullmatch("[a-f0-9]{32}",secret or ""):
        raise Err("کلید MTProto معتبر نیست")
    if m["mode"]=="tls":
        secret = "ee"+secret+_mt_host(m["domain"],True).encode().hex()
    elif m["mode"]=="secure":
        secret = "dd"+secret
    host = ib["endpoint"] or urlsplit(base_url()).hostname or ep_host(ib)
    if host != "localhost":
        host = _mt_host(host)
    port = ib["endpoint_port"] or ib["port"]
    query = "server="+quote(host,safe=":")+"&port="+str(port)+"&secret="+secret
    return dict(link="https://t.me/proxy?"+query, uri="tg://proxy?"+query, server=host,port=port,secret=secret)


def mt_unit(ib):
    return "sepipanel-mt@%d.service" % int(ib["id"])


def mt_path(ib):
    return os.path.join(MT_DIR,"config",str(int(ib["id"]))+".py")


def mt_up(ib):
    return run(["systemctl","is-active","--quiet",mt_unit(ib)],timeout=5)[0]==0


def mt_config(ib, mask=False):
    m = mt_of(ib)
    users = {}
    if mt_shared(ib):
        users["shared"] = ib["private_key"]
    else:
        for c in q("""SELECT c.*, ci.vuuid FROM clients c JOIN client_inbound ci ON c.id=ci.client_id
                      WHERE ci.inbound_id=? ORDER BY c.id""",(ib["id"],)):
            if client_state(c)=="active":
                users["u%d"%c["id"]] = c["vuuid"]
    if any(not re.fullmatch("[a-f0-9]{32}",token or "") for token in users.values()):
        raise Err("کلید MTProto نامعتبر است")
    cfg = dict(PORT=ib["port"],USERS={k:"********" for k in users} if mask else users,
               MODES={v:m["mode"]==v for v in ("classic","secure","tls")},
               LISTEN_ADDR_IPV4=m["listen"] if ":" not in m["listen"] else None,
               LISTEN_ADDR_IPV6="::" if m["dual"] else m["listen"] if ":" in m["listen"] else None,
               TLS_DOMAIN=m["domain"] or "localhost", MASK=False, FAST_MODE=False,
               PREFER_IPV6=m["prefer_ipv6"], PROXY_PROTOCOL=m["proxy_protocol"],
               USE_MIDDLE_PROXY=bool(m["ad_tag"]), AD_TAG="********" if mask and m["ad_tag"] else m["ad_tag"],
               CLIENT_HANDSHAKE_TIMEOUT=m["handshake"], CLIENT_KEEPALIVE=m["keepalive"],
               CLIENT_ACK_TIMEOUT=m["ack"], TG_CONNECT_TIMEOUT=m["connect"], TG_READ_TIMEOUT=m["read"],
               USER_MAX_TCP_CONNS={k:m["max_tcp"] for k in users} if m["max_tcp"] else {},
               CLIENT_IPS_LEN=0, METRICS_PORT=xray_api_port(ib),METRICS_LISTEN_ADDR_IPV4="127.0.0.1",
               METRICS_LISTEN_ADDR_IPV6=None,METRICS_EXPORT_LINKS=False)
    # Only literal assignments with fixed names. No user code or string interpolation into a shell.
    return "".join("%s = %r\n" % (key,value) for key,value in cfg.items())


MT_SERVICE = """[Unit]
Description=SepiPanel Telegram MTProto %i
After=network-online.target
Wants=network-online.target
[Service]
Type=simple
DynamicUser=yes
LoadCredential=proxy.py:/opt/sepipanel-mt/config/%i.py
ExecStart=/usr/bin/python3 -IB /opt/sepipanel-mt/mtprotoproxy.py %d/proxy.py
Restart=on-failure
RestartSec=8
NoNewPrivileges=yes
CapabilityBoundingSet=CAP_NET_BIND_SERVICE
AmbientCapabilities=CAP_NET_BIND_SERVICE
ProtectSystem=strict
ProtectHome=yes
PrivateTmp=yes
PrivateDevices=yes
RestrictAddressFamilies=AF_INET AF_INET6 AF_UNIX
LimitNOFILE=65536
UMask=0077
StandardOutput=null
StandardError=null
[Install]
WantedBy=multi-user.target
"""


def _mt_write(path,content,mode=0o600):
    if _read(path)==content:
        os.chmod(path, mode)
        return False
    with tempfile.TemporaryDirectory(dir=os.path.dirname(path)) as tmp:
        staged = os.path.join(tmp,"file")
        write_file(staged,content,mode,backup=False)
        os.replace(staged,path)
    return True


def mt_prepare():
    binary = os.path.join(MT_DIR,"mtprotoproxy.py")
    os.makedirs(MT_DIR,mode=0o755,exist_ok=True)
    os.chmod(MT_DIR,0o755)
    ver = run(["systemctl","--version"],timeout=5)[1].split()
    if len(ver)<2 or not ver[1].isdigit() or int(ver[1])<247:
        raise Err("سرویس MTProto به systemd نسخهٔ ۲۴۷ یا جدیدتر نیاز دارد")
    os.makedirs(os.path.join(MT_DIR,"config"),mode=0o700,exist_ok=True)
    if run(["/usr/bin/python3","-I","-c","import cryptography"],timeout=8)[0]:
        raise Err("بستهٔ python3-cryptography را نصب و دوباره تلاش کنید")
    if hashlib.sha256((_read(binary) or "").encode()).hexdigest()!=MT_SHA:
        url = "https://raw.githubusercontent.com/alexbers/mtprotoproxy/"+MT_REF+"/mtprotoproxy.py"
        try:
            with urllib.request.urlopen(url,timeout=18) as src:
                data = src.read(1048577)
            if hashlib.sha256(data).hexdigest()!=MT_SHA:
                raise Err("اثر انگشت هستهٔ MTProto با نسخهٔ مورد انتظار مطابقت ندارد")
            _mt_write(binary,data.decode(),0o644)
        except (OSError,ValueError,http.client.HTTPException):
            raise Err("دانلود هستهٔ MTProto از GitHub انجام نشد. دسترسی سرور را بررسی کنید")
    changed = _mt_write(MT_UNIT,MT_SERVICE,0o644)
    if changed and run(["systemctl","daemon-reload"])[0]:
        os.unlink(MT_UNIT)
        raise Err("بارگذاری سرویس MTProto ناموفق بود")


def mt_metrics(ib):
    # The upstream exporter sends one HTTP response immediately on connect.
    with socket.create_connection(("127.0.0.1",xray_api_port(ib)),timeout=1) as sock:
        with http.client.HTTPResponse(sock) as res:
            res.begin()
            if res.status!=200 or res.length is None or not 0<res.length<=16777216:
                raise ValueError("metrics unavailable")
            body = res.read().decode()
    if not re.search(r"^mtprotoproxy_uptime [0-9]",body,re.M):
        raise ValueError("unknown exporter")
    stats = {}
    for key,user,value in re.findall(
            r'^mtprotoproxy_user_(octets_from|octets_to|connects_curr)\{user="(u[0-9]+|shared)"\} ([0-9]{1,19})$',body,re.M):
        stats.setdefault(user,{})[key]=int(value)
    return stats


def _mt_charge(ib, stats):
    for name, stat in stats.items():
        if name=="shared" or len(stat)!=3:
            continue
        cid = int(name[1:])
        rx, tx = stat["octets_from"],stat["octets_to"]
        if max(rx,tx,cid)>=2**63:
            continue
        with transaction():
            row = q("SELECT * FROM client_inbound WHERE client_id=? AND inbound_id=?",(cid,ib["id"]),True)
            if not row:
                continue
            up = rx-row["last_rx"] if rx>=row["last_rx"] else rx
            down = tx-row["last_tx"] if tx>=row["last_tx"] else tx
            if up+down>=2**63:
                continue
            stamp = now() if stat["connects_curr"] or up or down else row["last_hs"]
            if not (up or down or stamp!=row["last_hs"]):
                continue
            x("UPDATE client_inbound SET last_rx=?,last_tx=?,last_hs=? WHERE client_id=? AND inbound_id=?",
              (rx,tx,stamp,cid,ib["id"]))
            if stamp:
                x("UPDATE clients SET last_seen=MAX(COALESCE(last_seen,0),?) WHERE id=?",(stamp,cid))
            _charge_traffic(cid,up,down)


def mt_snapshot(ib):
    try:
        stats = mt_metrics(ib)
    except (OSError,ValueError,http.client.HTTPException):
        return None
    _mt_charge(ib,stats)
    return stats


def collect_mt_stats():
    for ib in q("SELECT * FROM inbounds WHERE proto='mtproto' AND enabled=1"):
        if not APPLY_LOCK.acquire(False):
            return
        try:
            if mt_snapshot(ib) is None:
                event("inbound",ib["id"],"config","warn")
        finally:
            APPLY_LOCK.release()


def mt_fw(ib, add):
    if not ib["auto_rules"]:
        return True
    m = mt_of(ib)
    if ipaddress.ip_address(m["listen"]).is_loopback:
        return True
    ok = True
    for tool in (("iptables","ip6tables") if m["dual"] else ("ip6tables" if ":" in m["listen"] else "iptables",)):
        rule = ["INPUT","-p","tcp","--dport",str(ib["port"])]
        if m["listen"] not in ("0.0.0.0","::"):
            rule.extend(["-d",m["listen"]])
        rule.extend(["-m","comment","--comment","sepipanel-mt-%d"%ib["id"],"-j","ACCEPT"])
        exists = run([tool,"-C"]+rule,timeout=5)[0]==0
        if exists!=add and run([tool,"-I" if add else "-D"]+rule,timeout=5)[0]:
            ok = False
    return ok


def mt_teardown(ib):
    if mt_up(ib):
        mt_snapshot(ib)
    rc = run(["systemctl","disable","--now",mt_unit(ib)],timeout=32)[0]
    if rc and (os.path.exists(mt_path(ib)) or mt_up(ib)):
        return "توقف سرویس MTProto تأیید نشد"
    if not mt_fw(ib,False):
        return "حذف قانون فایروال MTProto ناموفق بود"
    try:
        os.unlink(mt_path(ib))
    except FileNotFoundError:
        pass
    return ""


def apply_mt(ib,restart=False):
    if not ib["enabled"]:
        return mt_teardown(ib)
    unit, path = mt_unit(ib),mt_path(ib)
    try:
        cfg = mt_config(ib)
        up = mt_up(ib)
        if up and not restart and _read(path)==cfg:
            return ""
        if up:
            mt_snapshot(ib)
        # Do not leave a running copy with stale credentials if an update fails.
        try:
            mt_prepare()
            _mt_write(path,cfg)
        except (Err,OSError):
            if _read(path)!=cfg and (up or os.path.exists(path)):
                mt_teardown(ib)
            raise
        if run(["systemctl","enable",unit],timeout=15)[0]:
            if up:
                run(["systemctl","stop",unit],timeout=30)
            raise Err("فعال‌سازی سرویس MTProto ناموفق بود. نسخهٔ systemd و فایل سرویس را بررسی کنید")
        if run(["systemctl","restart",unit],timeout=35)[0]:
            run(["systemctl","stop",unit],timeout=30)
            raise Err("راه‌اندازی MTProto ناموفق بود")
        x("UPDATE client_inbound SET last_rx=0,last_tx=0 WHERE inbound_id=?",(ib["id"],))
        # Upstream IP discovery can take four five-second timeouts before binding.
        end = time.monotonic()+26
        while time.monotonic()<end:
            if not mt_up(ib):
                break
            try:
                mt_metrics(ib)
                if not mt_fw(ib,True):
                    raise Err("MTProto اجرا شد اما تنظیم فایروال ناموفق بود")
                return ""
            except (OSError,ValueError,http.client.HTTPException):
                time.sleep(.4)
        raise Err("سرویس MTProto آماده نشد. پورت، آدرس، دسترسی اینترنت و نسخهٔ systemd را بررسی کنید")
    except Err as e:
        return str(e)
    except OSError:
        return "نوشتن فایل‌های سرویس MTProto ناموفق بود"


def mt_status(ib):
    try:
        stats = mt_metrics(ib) if ib["enabled"] else None
    except (OSError,ValueError,http.client.HTTPException):
        stats = None
    return dict(ready=stats is not None,users=len(stats or {}),
                connections=sum(r.get("connects_curr",0) for r in (stats or {}).values()),
                sent=sum(r.get("octets_to",0) for r in (stats or {}).values()),
                received=sum(r.get("octets_from",0) for r in (stats or {}).values()))



def parse_inbound(d, cur=None):
    if any(k in d and not isinstance(d[k], dict) for k in ("xcfg", "ovpn", "obf")):
        raise Err("ساختار تنظیمات اینباند نامعتبر است")
    proto = cur["proto"] if cur else str(d.get("proto") or "wg")
    nid = _ib_node(d, cur) if proto in ("vless", "ss", "trojan") else 0        # نود فقط برای VLESS/Shadowsocks/Trojan (Xray) معنی دارد
    o = _parse_inbound_core(d, cur)
    o["node_id"] = nid
    _reserve_existing()
    if "tcp" in ib_nets(o) and o["port"] in _api_ports(nid):
        raise Err("پورت انتخابی برای ارتباط داخلی Xray یا MTProto رزرو شده است")
    return o


def _parse_inbound_core(d, cur=None):
    proto = cur["proto"] if cur else str(d.get("proto") or "wg")
    if proto=="mtproto":
        return parse_mt(d,cur)
    if proto not in ("wg", "l2tp", "ovpn", "vless", "ss", "trojan"):
        raise Err("پروتکل نامعتبر است")
    if proto == "vless":
        return parse_vless(d, cur)
    if proto == "trojan":
        return parse_vless(d, cur, "trojan")
    if proto == "ss":
        return parse_ss(d, cur)
    if proto == "l2tp":
        return parse_l2tp(d, cur)
    if proto == "ovpn":
        return parse_ovpn(d, cur)
    cid = cur["id"] if cur else 0
    name = str(d.get("name", "")).strip()
    if not re.fullmatch(r"[A-Za-z0-9_=+.\-]{1,15}", name):
        raise Err("نام اینترفیس باید ۱ تا ۱۵ حرف انگلیسی/عدد/_ - . باشد")
    if q("SELECT 1 FROM inbounds WHERE name=? AND id!=?", (name, cid), True):
        raise Err("این نام اینترفیس قبلاً استفاده شده")
    port = num(d.get("port"), 0, 1, 65535, "پورت")
    if not port:
        raise Err("پورت لازم است")
    if q("SELECT 1 FROM inbounds WHERE port=? AND id!=? AND COALESCE(node_id,0)=0", (port, cid), True):
        raise Err("این پورت برای اینباند دیگری استفاده شده")
    try:
        a4 = ipaddress.ip_interface(str(d.get("address4", "")).strip())
        assert a4.version == 4 and a4.network.prefixlen <= 30
    except Exception:
        raise Err("آدرس IPv4 نامعتبر است (مثال 10.8.0.1/24)")
    a6s = str(d.get("address6", "") or "").strip()
    a6 = None
    if a6s:
        try:
            a6 = ipaddress.ip_interface(a6s)
            assert a6.version == 6 and a6.network.prefixlen <= 126
        except Exception:
            raise Err("آدرس IPv6 نامعتبر است (مثال fd42:42:0::1/64)")
    if cur:
        has = q("SELECT 1 FROM client_inbound WHERE inbound_id=?", (cid,), True)
        if has:
            if ipaddress.ip_interface(cur["address4"]).network != a4.network:
                raise Err("تا وقتی کلاینت دارد، ساب‌نت IPv4 قابل تغییر نیست (فقط IP سرور داخل همان ساب‌نت)")
            if cur["address6"] and a6 and ipaddress.ip_interface(cur["address6"]).network != a6.network:
                raise Err("تا وقتی کلاینت دارد، ساب‌نت IPv6 قابل تغییر نیست")
            used = {r["ip4"] for r in q("SELECT ip4 FROM client_inbound WHERE inbound_id=?", (cid,))}
            if a6 and q("SELECT 1 FROM client_inbound WHERE inbound_id=? AND ip6=?", (cid, str(a6.ip)), True):
                raise Err("IPv6 سرور با آدرس یکی از کلاینت‌ها یکی است")
            if a6 and not cur["address6"] and len(used) > a6.network.num_addresses - 2:
                raise Err("تعداد آدرس‌های IPv6 برای کاربران این اینباند کافی نیست")
            if str(a4.ip) in used:
                raise Err("IP سرور با IP یکی از کلاینت‌ها یکی است")
    priv = str(d.get("private_key", "") or "").strip()
    if cur and d.get("regen_keys"):
        priv = gen_private()
    elif priv:
        check_key(priv, "کلید خصوصی")
    elif cur:
        priv = cur["private_key"]
    else:
        priv = gen_private()
    ep = str(d.get("endpoint", "") or "").strip()
    if ep and not re.fullmatch(r"[A-Za-z0-9.\-:\[\]_]+", ep):
        raise Err("آدرس Endpoint نامعتبر است")
    mtu = num(d.get("mtu"), 0, 0, 9200, "MTU")
    cmtu = num(d.get("client_mtu"), 0, 0, 9200, "MTU کلاینت")
    if (0 < mtu < 576) or (0 < cmtu < 576):
        raise Err("MTU باید حداقل ۵۷۶ باشد")
    tbl = str(d.get("table_", "") or "").strip()
    if tbl and not re.fullmatch(r"off|auto|\d+|[A-Za-z0-9_\-]+", tbl):
        raise Err("مقدار Table نامعتبر است")
    fw = str(d.get("fwmark", "") or "").strip()
    if fw and not re.fullmatch(r"off|0x[0-9a-fA-F]+|\d+", fw):
        raise Err("مقدار FwMark نامعتبر است")
    nat = str(d.get("nat_iface", "") or "").strip()
    if nat and not re.fullmatch(r"[A-Za-z0-9_.\-]{1,15}", nat):
        raise Err("نام اینترفیس خروجی نامعتبر است")
    obf = parse_obf(d.get("obf") or {}) if d.get("obf_enabled") else {}
    if port in (500, 4500) and q("SELECT 1 FROM inbounds WHERE proto='l2tp'", (), True):
        raise Err("پورت 500 و 4500 برای IPsec اینباند L2TP رزرو است")
    return dict(
        proto="wg", psk="", ovpn="", pki="", xcfg="",
        obf=json.dumps(obf) if obf else "", exclude_sub=1 if d.get("exclude_sub") else 0,
        name=name, remark=oneline(d.get("remark"))[:100], port=port, private_key=priv,
        public_key=pub_from_private(priv), address4=str(a4), address6=str(a6) if a6 else "", endpoint=ep,
        endpoint_port=num(d.get("endpoint_port"), 0, 0, 65535, "پورت Endpoint"), dns=check_dns(d.get("dns")),
        mtu=mtu, table_=tbl, fwmark=fw,
        pre_up="\n".join(lines(d.get("pre_up"))), post_up="\n".join(lines(d.get("post_up"))),
        pre_down="\n".join(lines(d.get("pre_down"))), post_down="\n".join(lines(d.get("post_down"))),
        auto_rules=1 if d.get("auto_rules") else 0, nat_iface=nat, use_psk=1 if d.get("use_psk") else 0,
        client_allowed_ips=check_cidrs(d.get("client_allowed_ips") or "0.0.0.0/0, ::/0", "AllowedIPs کلاینت"),
        client_keepalive=num(d.get("client_keepalive"), 0, 0, 65535, "Keepalive"), client_mtu=cmtu)


# ------------------------------ تولید کانفیگ ------------------------------
def usage_state(c):
    if c["expiry"] and now() >= c["expiry"]:
        return "expired"
    if c["limit_bytes"] and (c["up_bytes"] + c["down_bytes"]) >= c["limit_bytes"]:
        return "limit"
    return "active"


def admin_state(a):
    if not a["enabled"]:
        return "disabled"
    if a["expiry"] and now() >= a["expiry"]:
        return "expired"
    if a["limit_bytes"] and a["used_bytes"] >= a["limit_bytes"]:
        return "limit"
    return "active"


ADM_STATE = {}
KEY_STATE = {}


def admin_inbounds(aid):
    return {r["inbound_id"] for r in q(
        "SELECT ci.inbound_id FROM client_inbound ci JOIN clients c ON c.id=ci.client_id WHERE c.owner_id=?", (aid,))}


def client_state(c):
    if not c["enabled"]:
        return c["reason"] or "disabled"
    st = usage_state(c)
    if st != "active":
        return st
    oid = c["owner_id"] if "owner_id" in c.keys() else 0
    if oid:
        a = q("SELECT * FROM admins WHERE id=?", (oid,), True)
        if a and admin_state(a) != "active":
            return "admin"      # حجم/اعتبار ادمین صاحب کلاینت تمام شده یا ادمین غیرفعال است
    kid = c["key_id"] if "key_id" in c.keys() else 0
    if kid:
        k = q("SELECT * FROM api_keys WHERE id=?", (kid,), True)
        if k and key_quota_state(k) != "active":
            return "key"        # حجم/زمان کلید API ساخنده‌ی کلاینت تمام شده
    return "active"


def auto_rule_lines(ib):
    out = ib["nat_iface"] or detect_iface()
    n4 = ipaddress.ip_interface(ib["address4"]).network
    up = ["sysctl -w net.ipv4.ip_forward=1",
          "iptables -I FORWARD -i %i -j ACCEPT", "iptables -I FORWARD -o %i -j ACCEPT",
          f"iptables -t nat -A POSTROUTING -s {n4} -o {out} -j MASQUERADE"]
    down = ["iptables -D FORWARD -i %i -j ACCEPT", "iptables -D FORWARD -o %i -j ACCEPT",
            f"iptables -t nat -D POSTROUTING -s {n4} -o {out} -j MASQUERADE"]
    if ib["address6"]:
        n6 = ipaddress.ip_interface(ib["address6"]).network
        up += ["sysctl -w net.ipv6.conf.all.forwarding=1",
               "ip6tables -I FORWARD -i %i -j ACCEPT", "ip6tables -I FORWARD -o %i -j ACCEPT",
               f"ip6tables -t nat -A POSTROUTING -s {n6} -o {out} -j MASQUERADE"]
        down += ["ip6tables -D FORWARD -i %i -j ACCEPT", "ip6tables -D FORWARD -o %i -j ACCEPT",
                 f"ip6tables -t nat -D POSTROUTING -s {n6} -o {out} -j MASQUERADE"]
    return up, down


def server_conf(ib, mask=False):
    L = ["[Interface]", f"# {oneline(ib['remark']) or ib['name']}"]
    L.append("Address = " + ib["address4"] + (", " + ib["address6"] if ib["address6"] else ""))
    L.append(f"ListenPort = {ib['port']}")
    L.append("PrivateKey = " + ("********" if mask else ib["private_key"]))
    if ib["mtu"]:
        L.append(f"MTU = {ib['mtu']}")
    if ib["table_"]:
        L.append(f"Table = {ib['table_']}")
    if ib["fwmark"]:
        L.append(f"FwMark = {ib['fwmark']}")
    for k, v in obf_lines(ib):
        L.append(f"{k} = {v}")
    au, ad = auto_rule_lines(ib) if ib["auto_rules"] else ([], [])
    for key, extra_first, auto in (("PreUp", lines(ib["pre_up"]), []), ("PostUp", au, lines(ib["post_up"])),
                                   ("PreDown", lines(ib["pre_down"]), []), ("PostDown", lines(ib["post_down"]), ad)):
        for cmd in extra_first + auto:
            L.append(f"{key} = {cmd}")
    rows = q("""SELECT c.*, ci.ip4, ci.ip6, ci.psk, ci.extra_allowed FROM client_inbound ci
                JOIN clients c ON c.id=ci.client_id WHERE ci.inbound_id=? ORDER BY c.id""", (ib["id"],))
    for r in rows:
        if client_state(r) != "active":
            continue
        allowed = [r["ip4"] + "/32"] + ([r["ip6"] + "/128"] if r["ip6"] else [])
        if r["extra_allowed"]:
            allowed += [p for p in r["extra_allowed"].split(", ") if p]
        L += ["", "[Peer]", f"# {oneline(r['name'])}", f"PublicKey = {r['public_key']}"]
        if r["psk"]:
            L.append("PresharedKey = " + ("********" if mask else r["psk"]))
        L.append("AllowedIPs = " + ", ".join(allowed))
    return "\n".join(L) + "\n"


def ep_host(ib):
    h = ib["endpoint"]
    if not h and ib_node(ib):
        n = q("SELECT address FROM nodes WHERE id=?", (ib_node(ib),), True)
        h = n["address"] if n else ""
    if not h:
        try:
            h = urlsplit("//" + request.host).hostname or "SERVER_IP"
        except Exception:
            h = "SERVER_IP"
    return h


def endpoint_str(ib):
    h = ep_host(ib)
    if ":" in h and not h.startswith("["):
        h = f"[{h}]"
    return f"{h}:{ib['endpoint_port'] or ib['port']}"


def link_params(ci, ib):
    addr = ci["ip4"] + "/32" + (f", {ci['ip6']}/128" if ci["ip6"] else "")
    dns = ci["dns"] or ib["dns"]
    mtu = ci["mtu"] or ib["client_mtu"] or ib["mtu"]
    ka = ib["client_keepalive"] if ci["keepalive"] < 0 else ci["keepalive"]
    allowed = ci["allowed_ips"] or ib["client_allowed_ips"] or "0.0.0.0/0, ::/0"
    return addr, dns, mtu, ka, allowed


def l2tp_info(c, ci, ib):
    return dict(type="L2TP/IPsec PSK", server=ep_host(ib), username=ci["l2tp_user"], password=ci["l2tp_pass"], psk=ib["psk"])


def build_conf(c, ci, ib):
    if is_mt(ib):
        return mt_links(ib,ci["vuuid"])["link"]+"\n"
    if is_vless(ib):
        return vless_link(c, ci, ib) + "\n"
    if is_ovpn(ib):
        return ovpn_client_conf(c, ci, ib)
    if is_l2tp(ib):
        i = l2tp_info(c, ci, ib)
        return (f"# L2TP/IPsec PSK — {oneline(c['name'])} @ {ib['name']}\nServer = {i['server']}\n"
                f"Username = {i['username']}\nPassword = {i['password']}\nIPsec PSK = {i['psk']}\n")
    addr, dns, mtu, ka, allowed = link_params(ci, ib)
    L = ["[Interface]", f"# {oneline(c['name'])} @ {ib['name']}", f"PrivateKey = {c['private_key']}", f"Address = {addr}"]
    if dns:
        L.append(f"DNS = {dns}")
    if mtu:
        L.append(f"MTU = {mtu}")
    for k, v in obf_lines(ib):
        L.append(f"{k} = {v}")
    L += ["", "[Peer]", f"PublicKey = {ib['public_key']}"]
    if ci["psk"]:
        L.append(f"PresharedKey = {ci['psk']}")
    L += [f"AllowedIPs = {allowed}", f"Endpoint = {endpoint_str(ib)}"]
    if ka:
        L.append(f"PersistentKeepalive = {ka}")
    return "\n".join(L) + "\n"


SUB_REMARK_DEFAULT = "{status} {inbound} | {left} | {days}"
STATE_FA = {"active": "فعال", "expired": "منقضی", "limit": "حجم تمام", "disabled": "غیرفعال", "admin": "غیرفعال", "key": "غیرفعال"}


def link_remark(c, ci, ib):
    label = _link_remark(c, ci, ib)
    if isinstance(ib, dict) and ib.get("_arvan_domain"):
        return label+" · "+ib["_arvan_domain"]
    return label


def _link_remark(c, ci, ib):
    """نام داینامیک هر کانفیگ در اپ کلاینت (مثلاً «🟢 آلمان | 12.3 GB | 20 روز»)؛ قالبش از تنظیمات است. قالب خالی = نام ساده"""
    plain = f"{c['name']}-{ib['name']}"
    tpl = getattr(g, "list_remark", None) if g else None
    if tpl is None:
        tpl = setting("sub_remark", SUB_REMARK_DEFAULT)
    if not tpl:
        return plain
    st = client_state(c)
    lim = c["limit_bytes"] or 0
    used = (c["up_bytes"] or 0) + (c["down_bytes"] or 0)
    exp = c["expiry"] or 0
    d = -(-(exp - now()) // 86400) if exp else None        # روزِ باقی‌مانده (رو به بالا)
    left_b = max(0, lim - used) if lim else None
    low = (lim and left_b <= lim * 0.1) or (d is not None and 0 < d <= 3)
    vals = dict(status="🔴" if st != "active" else "🟡" if low else "🟢", state=STATE_FA.get(st, st),
                name=c["name"], inbound=(ib["remark"] if ib["remark"] and tor_is_exit(ib) else ib["name"]), remark=ib["remark"] or ib["name"],
                left="∞" if left_b is None else fmt_b(left_b), used=fmt_b(used), limit="∞" if not lim else fmt_b(lim),
                days="∞" if d is None else (f"{d} روز" if d > 0 else "منقضی"))
    out = oneline(re.sub(r"\{(\w+)\}", lambda m: str(vals.get(m.group(1), m.group(0))), tpl))[:120]
    return out or plain


def build_uri(c, ci, ib):
    if is_mt(ib):
        return mt_links(ib,ci["vuuid"])["uri"]
    if is_vless(ib):
        return vless_link(c, ci, ib)
    addr, dns, mtu, ka, allowed = link_params(ci, ib)
    host = ep_host(ib)
    if ":" in host and not host.startswith("["):
        host = f"[{host}]"
    P = [("publickey", quote(ib["public_key"], safe="")), ("address", quote(addr.replace(" ", ""), safe=",/:"))]
    if ci["psk"]:
        P.append(("presharedkey", quote(ci["psk"], safe="")))
    if mtu:
        P.append(("mtu", str(mtu)))
    if ka:
        P.append(("keepalive", str(ka)))
    return (f"wireguard://{quote(c['private_key'], safe='')}@{host}:{ib['endpoint_port'] or ib['port']}?"
            + "&".join(f"{k}={v}" for k, v in P) + "#" + quote(link_remark(c, ci, ib)))


# ------------------------------ VLESS (Xray-core) ------------------------------
XRAY_BIN, XRAY_DIR = "/usr/local/bin/xray", "/etc/sepipanel/xray"
XRAY_UNIT = "/etc/systemd/system/sepipanel-xray@.service"
XRAY_TRANSPORTS = ("tcp", "ws", "grpc", "httpupgrade", "xhttp", "kcp")
XRAY_FP = ("chrome", "firefox", "safari", "ios", "android", "edge", "360", "qq", "random", "randomized", "")
XRAY_DEFAULT = dict(listen="0.0.0.0", transport="tcp", security="reality", flow="xtls-rprx-vision", packet_encoding="",
                    fp="chrome", reality_dest="www.microsoft.com:443", server_names="www.microsoft.com", short_ids="",
                    spider_x="/", reality_pub="", tls_mode="panel", tls_cert="", tls_key="", sni="", alpn="h2,http/1.1",
                    min_ver="1.2", reject_sni=0, allow_insecure=0, path="/", host="", service_name="", authority="",
                    multi_mode=0, xhttp_mode="auto", tcp_header="none", kcp_header="none", kcp_seed="",
                    fallback_dest="", fallback_xver=0, sniffing=1, route_only=0, block_bt=0, block_private=0,
                    domain_strategy="AsIs", tfo=0, extra_stream="", custom_sub=0,
                    ss_method="2022-blake3-aes-128-gcm", ss_network="tcp,udp", exit="")
PRIVATE_CIDRS = ["0.0.0.0/8", "10.0.0.0/8", "100.64.0.0/10", "127.0.0.0/8", "169.254.0.0/16", "172.16.0.0/12", "192.0.0.0/24",
                 "192.168.0.0/16", "198.18.0.0/15", "224.0.0.0/4", "240.0.0.0/4", "::1/128", "fc00::/7", "fe80::/10"]


def _x25519(k, u=9):
    """X25519 خالص پایتون (RFC 7748) تا ساخت کلید Reality به xray نیاز نداشته باشد"""
    p, a24 = 2 ** 255 - 19, 121665
    kb = bytearray(k); kb[0] &= 248; kb[31] &= 127; kb[31] |= 64
    k = int.from_bytes(kb, "little")
    x1, x2, z2, x3, z3, swap = u, 1, 0, u, 1, 0
    for t in range(254, -1, -1):
        kt = (k >> t) & 1
        swap ^= kt
        if swap:
            x2, x3, z2, z3 = x3, x2, z3, z2
        swap = kt
        A, B = (x2 + z2) % p, (x2 - z2) % p
        AA, BB = A * A % p, B * B % p
        E = (AA - BB) % p
        C, D = (x3 + z3) % p, (x3 - z3) % p
        DA, CB = D * A % p, C * B % p
        x3, z3 = (DA + CB) ** 2 % p, x1 * (DA - CB) ** 2 % p
        x2, z2 = AA * BB % p, E * (AA + a24 * E) % p
    if swap:
        x2, x3, z2, z3 = x3, x2, z3, z2
    return (x2 * pow(z2, p - 2, p) % p).to_bytes(32, "little")


def _b64u(b):
    return base64.urlsafe_b64encode(b).decode().rstrip("=")


def reality_keypair(priv_b64=""):
    if priv_b64:
        try:
            raw = base64.urlsafe_b64decode(priv_b64 + "=" * (-len(priv_b64) % 4))
            assert len(raw) == 32
        except Exception:
            raise Err("کلید خصوصی Reality نامعتبر است (باید base64url و ۴۳ کاراکتر باشد)")
    else:
        raw = bytearray(secrets.token_bytes(32)); raw[0] &= 248; raw[31] &= 127; raw[31] |= 64; raw = bytes(raw)
    return _b64u(raw), _b64u(_x25519(raw))


def xcfg_of(ib):
    try:
        o = json.loads(ib["xcfg"]) if ib["xcfg"] else {}
    except Exception:
        o = {}
    return {**XRAY_DEFAULT, **(o if isinstance(o,dict) else {})}


def gen_short_id():
    return secrets.token_hex(8)


def check_reality_dest(host, port=443, sni=None, timeout=6):
    """از سمت این سرور به dest وصل می‌شود: TLS 1.3 و h2 داشته باشد (شرط Reality)"""
    host = str(host or "").strip()
    if not re.fullmatch(r"[A-Za-z0-9.\-]{1,253}", host):
        raise Err("نام دامنه نامعتبر است")
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
    ctx.check_hostname = False; ctx.verify_mode = ssl.CERT_NONE
    try:
        ctx.set_alpn_protocols(["h2", "http/1.1"])
    except Exception:
        pass
    t0 = time.time()
    try:
        with socket.create_connection((host, int(port)), timeout=timeout) as sk:
            with ctx.wrap_socket(sk, server_hostname=sni or host) as ss:
                ver, alpn = ss.version(), ss.selected_alpn_protocol()
    except Exception as e:
        return dict(ok=False, error=f"اتصال/هندشیک ناموفق: {str(e)[:120]}")
    ms = int((time.time() - t0) * 1000)
    good = ver == "TLSv1.3" and alpn == "h2"
    return dict(ok=good, tls=ver, alpn=alpn or "-", ms=ms,
                note="مناسب Reality است" if good else "برای Reality باید TLS 1.3 و h2 داشته باشد؛ دامنهٔ دیگری امتحان کنید")


def xray_bin():
    return shutil.which("xray") or (XRAY_BIN if os.path.exists(XRAY_BIN) else None)


def ensure_xray():
    if xray_bin():
        return ""
    arch = {"x86_64": "64", "amd64": "64", "aarch64": "arm64-v8a", "arm64": "arm64-v8a", "armv7l": "arm32-v7a",
            "i686": "32", "i386": "32", "s390x": "s390x"}.get(platform.machine().lower())
    if not arch:
        return f"معماری {platform.machine()} پشتیبانی نمی‌شود؛ xray را دستی نصب کنید"
    url = f"https://github.com/XTLS/Xray-core/releases/latest/download/Xray-linux-{arch}.zip"
    try:
        d = tempfile.mkdtemp()
        zp = os.path.join(d, "x.zip")
        with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "sepipanel"}), timeout=120) as r, open(zp, "wb") as f:
            shutil.copyfileobj(r, f)
        with zipfile.ZipFile(zp) as z:
            with z.open("xray") as src, open(XRAY_BIN + ".new", "wb") as dst:
                shutil.copyfileobj(src, dst)
        os.chmod(XRAY_BIN + ".new", 0o755)
        os.replace(XRAY_BIN + ".new", XRAY_BIN)
        shutil.rmtree(d, ignore_errors=True)
    except Exception as e:
        return f"دانلود Xray-core ناموفق بود ({str(e)[:140]}). دستی نصب کنید: bash -c \"$(curl -L https://github.com/XTLS/Xray-install/raw/main/install-release.sh)\" @ install"
    return "" if xray_bin() else "نصب Xray-core ناموفق بود"


def xray_unit_text(b):
    return f"""[Unit]
Description=SepiPanel Xray (%i)
After=network-online.target
Wants=network-online.target

[Service]
ExecStart={b} run -c {XRAY_DIR}/%i.json
Restart=on-failure
RestartSec=3
LimitNOFILE=1048576

[Install]
WantedBy=multi-user.target
"""


def ensure_xray_unit():
    b = xray_bin() or XRAY_BIN
    write_file(XRAY_UNIT, xray_unit_text(b), 0o644, backup=False)
    run(["systemctl", "daemon-reload"], timeout=20)


def xray_path(ib):
    return f"{XRAY_DIR}/{ib['name']}.json"


def xray_unit(ib):
    return f"sepipanel-xray@{ib['name']}"


def xray_up(ib):
    if ib_node(ib):
        return node_up(ib)           # وضعیت نود از آخرین بررسی SSH (در NODE_STATE) خوانده می‌شود
    return run(["systemctl", "is-active", "--quiet", xray_unit(ib)], timeout=8)[0] == 0


def _api_ports(nid):
    return {r[0] for r in q("SELECT port FROM xray_ports WHERE node_id=?", (nid,))}


def xray_api_port(ib):
    # Shared internal port registry for Xray API and local MTProto metrics.
    iid = int(ib["id"])
    with LOCK:
        row = q("SELECT port FROM xray_ports WHERE inbound_id=?", (iid,), True)
        if row:
            return row[0]
        current = q("SELECT * FROM inbounds WHERE id=?", (iid,), True)
        if not current or not (is_vless(current) or is_mt(current)):
            raise Err("اینباند مورد نظر برای رزرو پورت وجود ندارد")
        nid = ib_node(current)
        used = _api_ports(nid)
        used.update(r[0] for r in q("SELECT port FROM inbounds WHERE COALESCE(node_id,0)=?", (nid,)))
        if not nid:
            used.update([RUN["port"], panel_cfg()["port"], WARP_PORT])
            for tor in q("SELECT port FROM tor_locs"):
                used.update((tor[0], tor[0]+1))
        old = 0
        if not nid and not is_mt(current):
            try:
                old = int(json.loads(_read(xray_path(current)) or "{}")["inbounds"][0]["port"])
            except (ValueError, IndexError, TypeError, KeyError):
                pass
        seed = 31000 + iid
        legacy = {r[0] for r in q("SELECT port FROM inbounds")}
        while seed in legacy and seed <= 65535:
            seed += 1000
        def available(p):
            return (1024 <= p <= 65535 and p not in used and
                    (not is_mt(current) or port_free(p)))
        port = next((p for p in (old,seed) if available(p)),None)
        if port is None:
            port = next((p for p in range(31000,65536) if available(p)), None)
        if port is None:
            raise Err("پورت داخلی آزاد پیدا نشد")
        x("INSERT INTO xray_ports(inbound_id,node_id,port) VALUES(?,?,?)", (iid,nid,port))
        return port


def _reserve_existing():
    for row in q("SELECT id FROM inbounds WHERE proto IN ('vless','ss','trojan','mtproto') AND id NOT IN "
                 "(SELECT inbound_id FROM xray_ports) ORDER BY id"):
        xray_api_port(row)


def xray_net(ib):
    return "udp" if xcfg_of(ib)["transport"] == "kcp" else "tcp"


def xray_nets(ib):
    """پروتکل‌های لایه ۴ که اینباند روی پورتش گوش می‌دهد (Shadowsocks می‌تواند tcp و udp با هم باشد)"""
    if is_ss(ib):
        n = [x_ for x_ in str(xcfg_of(ib).get("ss_network") or "tcp,udp").split(",") if x_ in ("tcp", "udp")]
        return n or ["tcp", "udp"]
    return [xray_net(ib)]


def ib_nets(r):
    if is_mt(r):
        return {"tcp"}
    if r["proto"] in ("wg", "l2tp"):
        return {"udp"}
    if r["proto"] == "ovpn":
        return {ovpn_of(r)["transport"]}
    return set(xray_nets(r))


def xray_email(cid, iid):
    return f"{cid}-{iid}@sp"


def _comma(s):
    return [p.strip() for p in re.split(r"[,\s]+", str(s or "")) if p.strip()]


def _selfsigned(cn, san):
    with tempfile.TemporaryDirectory() as d:
        P = lambda n: os.path.join(d, n)
        _ssl(["req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1", "-nodes", "-keyout", P("k"), "-out", P("c"),
              "-days", "3650", "-sha256", "-subj", f"/CN={cn}", "-addext", f"subjectAltName={san}"])
        return _read(P("c")), _read(P("k"))


def _is_ip(h):
    try:
        ipaddress.ip_address(h.strip("[]"))
        return True
    except ValueError:
        return False


# Optional per-inbound settings. Old records inherit omissions from XRAY_DEFAULT.
SOCKET_FIELDS = {"tcpKeepAliveIdle": 32767, "tcpKeepAliveInterval": 32767,
                 "tcpUserTimeout": 2147483647, "tcpMaxSeg": 65535}
XHTTP_FIELDS = {"scMaxEachPostBytes": 67108864, "scMinPostsIntervalMs": 60000,
                "scMaxBufferedPosts": 1024, "serverMaxHeaderBytes": 16777216}
SNIFF_TYPES = ("http", "tls", "quic")
XRAY_DEFAULT.update(dict.fromkeys((*SOCKET_FIELDS, *XHTTP_FIELDS, "heartbeatPeriod",
                                   "tcpMptcp", "v6only", "metadata_only", "resume_tls"), 0))
XRAY_DEFAULT.update({"sniff_" + k: 1 for k in SNIFF_TYPES})
XRAY_DEFAULT.update(max_ver="", arvan_hosts="", sniff_ips="", sniff_domains="", request_headers="", fallback_rules=[])


def _fallback_port(dest):
    m = re.fullmatch(r"(?:(\[[0-9a-fA-F:]+\]|[a-zA-Z0-9.-]{1,253}):)?([0-9]{1,5})", dest)
    return bool(m and 1 <= int(m[2]) <= 65535 and (not m[1] or not m[1].startswith("[") or _is_ip(m[1])))


def _fallback_rules(rules):
    if not isinstance(rules, list) or len(rules) > 32:
        raise Err("حداکثر ۳۲ قانون Fallback قابل ثبت است")
    seen, out = set(), []
    for r in rules:
        if not isinstance(r, dict) or set(r) - {"name", "alpn", "path", "dest", "xver"}:
            raise Err("قانون Fallback نامعتبر است")
        name, alpn, path, dest, ver = (str(r.get(k, "")).strip() for k in ("name", "alpn", "path", "dest", "xver"))
        name = name.lower()
        if name and not re.fullmatch(r"[a-zA-Z0-9.-]{1,253}", name):
            raise Err("SNI قانون Fallback معتبر نیست")
        if alpn not in ("", "h2", "http/1.1") or ver not in ("", "0", "1", "2"):
            raise Err("ALPN یا نسخهٔ PROXY معتبر نیست")
        if path and not re.fullmatch(r"/[!-~]{0,255}", path):
            raise Err("مسیر Fallback باید با / شروع شود و فاصله نداشته باشد")
        key = (name, alpn, path)
        if not any(key) or key in seen:
            raise Err("برای هر قانون شرط متفاوت وارد کنید. مقصد بدون شرط را در فیلد پیش‌فرض بنویسید")
        seen.add(key)
        if not _fallback_port(dest):
            raise Err("مقصد Fallback باید پورت یا آدرس همراه پورت باشد")
        out.append(dict(name=name, alpn=alpn, path=path, dest=int(dest) if dest.isdigit() else dest, xver=int(ver or 0)))
    return out


def _parse_xray_options(o, g, strv, flag):
    def integer(k, maximum):
        v = strv(k) or "0"
        if not re.fullmatch(r"[0-9]{1,10}", v) or int(v) > maximum:
            raise Err(f"{k} باید عدد صحیح بین ۰ و {maximum} باشد")
        o[k] = int(v)

    for k, limit in SOCKET_FIELDS.items():
        integer(k, limit)
    if 0 < o["tcpMaxSeg"] < 536:
        raise Err("TCP MSS باید صفر یا دست‌کم ۵۳۶ باشد")
    o["tcpMptcp"], o["v6only"] = flag("tcpMptcp"), flag("v6only")
    if o["v6only"] and ":" not in o["listen"]:
        raise Err("برای IPv6 Only آدرس Listen باید IPv6 باشد")
    if o["sniffing"]:
        o["metadata_only"] = flag("metadata_only")
        for k in SNIFF_TYPES:
            o["sniff_" + k] = flag("sniff_" + k)
        if not any(o["sniff_" + k] for k in SNIFF_TYPES) and not o["metadata_only"]:
            raise Err("حداقل یک پروتکل تشخیص ترافیک انتخاب یا Sniffing را خاموش کنید")
        ips, domains = _comma(strv("sniff_ips")), _comma(strv("sniff_domains"))
        if len(ips) + len(domains) > 256:
            raise Err("حداکثر ۲۵۶ استثنا برای تشخیص ترافیک مجاز است")
        try:
            o["sniff_ips"] = ",".join(str(ipaddress.ip_network(i, strict=False)) for i in ips)
        except ValueError:
            raise Err("استثنای IP باید آدرس یا CIDR معتبر باشد")
        if any(not re.fullmatch(r"(?:full:|domain:)?[A-Za-z0-9_.-]{1,253}", d) for d in domains):
            raise Err("دامنهٔ استثنا نامعتبر است")
        o["sniff_domains"] = ",".join(domains)

    t = o["transport"]
    if o["security"] == "tls":
        o["max_ver"], o["resume_tls"] = strv("max_ver"), flag("resume_tls")
        if o["max_ver"] and (o["max_ver"] not in ("1.2", "1.3") or o["max_ver"] < o["min_ver"]):
            raise Err("حداکثر نسخهٔ TLS باید ۱.۲ یا ۱.۳ و حداقل برابر نسخهٔ پایین باشد")
        if t == "tcp":
            o["fallback_rules"] = _fallback_rules(g("fallback_rules"))
    if t == "ws":
        integer("heartbeatPeriod", 86400)
    if t == "xhttp":
        for k, limit in XHTTP_FIELDS.items():
            integer(k, limit)
    if t in ("ws", "httpupgrade", "xhttp") and strv("request_headers"):
        headers, names = [], set()
        for line in strv("request_headers").split("\n"):
            if not line.strip():
                continue
            k, sep, v = line.partition(":")
            k, v = k.strip(), v.strip()
            if (not sep or not re.fullmatch(r"[A-Za-z0-9_-]{1,80}", k) or not re.fullmatch(r"[ -~]{1,1024}", v)
                    or k.lower() in names or k.lower() in ("host", "connection", "upgrade", "content-length",
                                                          "transfer-encoding", "proxy-authorization")
                    or k.lower().startswith("sec-websocket-") or len(headers) >= 16):
                raise Err("هدر نامعتبر، تکراری یا رزروشده است. Host را در فیلد خودش وارد کنید")
            names.add(k.lower())
            headers.append(k + ": " + v)
        o["request_headers"] = "\n".join(headers)


def _transport_options(o, server):
    opts = {}
    if o["request_headers"]:
        opts["headers"] = dict(line.split(": ", 1) for line in o["request_headers"].splitlines())
    if o["transport"] == "ws" and o["heartbeatPeriod"]:
        opts["heartbeatPeriod"] = o["heartbeatPeriod"]
    if o["transport"] == "xhttp":
        opts.update({k: o[k] for k in XHTTP_FIELDS if o[k] and (server or k not in ("serverMaxHeaderBytes", "scMaxBufferedPosts"))})
    return opts


def _extend_stream(st, o, server):
    t = o["transport"]
    if t in ("ws", "xhttp", "httpupgrade"):
        st[t + "Settings"].update(_transport_options(o, server))
    if o["security"] == "tls":
        tls = st["tlsSettings"]
        if o["max_ver"]:
            tls.update(minVersion=o["min_ver"], maxVersion=o["max_ver"])
        if o["resume_tls"]:
            tls["enableSessionResumption"] = True
    if server:
        opts = {k: o[k] for k in SOCKET_FIELDS if o[k]}
        for key, field in (("tcpFastOpen", "tfo"), ("tcpMptcp", "tcpMptcp"), ("v6only", "v6only")):
            if o[field]:
                opts[key] = True
        if opts:
            st["sockopt"] = opts


def _inbound_sniffing(o):
    enabled = [k for k in SNIFF_TYPES if o["sniff_" + k]]
    opts = dict(enabled=True, destOverride=enabled, routeOnly=bool(o["route_only"]))
    if o["metadata_only"]:
        opts["metadataOnly"] = True
    if o["sniff_domains"]:
        opts["domainsExcluded"] = _comma(o["sniff_domains"])
    if o["sniff_ips"]:
        opts["ipsExcluded"] = _comma(o["sniff_ips"])
    return opts


def parse_vless(d, cur=None, proto="vless"):
    """VLESS و Trojan (هر دو روی Xray با streamSettings یکسان)؛ تفاوت: Trojan فقط password دارد، flow و packetEncoding ندارد"""
    cid = cur["id"] if cur else 0
    nid = _ib_node(d, cur)
    name = str(d.get("name", "")).strip()
    if not re.fullmatch(r"[A-Za-z0-9_=+.\-]{1,15}", name):
        raise Err("نام اینباند باید ۱ تا ۱۵ حرف انگلیسی/عدد/_ - . باشد")
    if q("SELECT 1 FROM inbounds WHERE name=? AND id!=?", (name, cid), True):
        raise Err("این نام قبلاً استفاده شده")
    port = num(d.get("port"), 0, 1, 65535, "پورت")
    if not port:
        raise Err("پورت لازم است")
    xv = d.get("xcfg") or {}
    if proto == "trojan" and not cur and "security" not in xv:
        xv = {**xv, "security": "tls"}          # پیش‌فرض Trojan: TLS
    old = xcfg_of(cur) if cur else dict(XRAY_DEFAULT)
    g = lambda k: xv.get(k, old.get(k, XRAY_DEFAULT[k]))
    strv = lambda k: str(g(k) if g(k) is not None else "").strip()
    flag = lambda k: 1 if g(k) in (True, 1, "1", "true", "on") else 0
    o = dict(XRAY_DEFAULT)
    o["transport"] = strv("transport") or "tcp"
    if o["transport"] not in XRAY_TRANSPORTS:
        raise Err("ترنسپورت نامعتبر است")
    o["security"] = strv("security") or "none"
    if o["security"] not in ("none", "tls", "reality"):
        raise Err("نوع امنیت نامعتبر است")
    t, sec = o["transport"], o["security"]
    net = "udp" if t == "kcp" else "tcp"
    if sec != "none" and t == "kcp":
        raise Err("mKCP از TLS/Reality پشتیبانی نمی‌کند؛ امنیت را none بگذارید")
    if sec == "reality" and t not in ("tcp", "grpc", "xhttp"):
        raise Err("Reality فقط با TCP، gRPC یا xHTTP کار می‌کند")
    # تداخل پورت
    pp = num(setting("panel_port"), PANEL_PORT, 1, 65535, "پورت پنل")
    if net == "tcp" and port == pp and not nid:
        raise Err("این پورت را خود پنل استفاده می‌کند")
    if tor_port_clash(port, nid):
        raise Err("این پورت برای Tor یا WARP (محلی) رزرو شده؛ پورت دیگری انتخاب کنید")
    for r in q("SELECT * FROM inbounds WHERE id!=? AND port=? AND COALESCE(node_id,0)=?", (cid, port, nid)):
        if net in ib_nets(r):
            raise Err(f"پورت {port}/{net} برای اینباند «{r['name']}» استفاده شده")
    if not nid and net == "udp" and port in (500, 4500, 1701) and q("SELECT 1 FROM inbounds WHERE proto='l2tp'", (), True):
        raise Err("پورت‌های 500، 4500 و 1701 برای L2TP رزرو است")
    lst = strv("listen") or "0.0.0.0"
    try:
        ipaddress.ip_address(lst)
    except ValueError:
        raise Err("آدرس listen باید IP معتبر باشد (0.0.0.0 یا ::)")
    o["listen"] = lst
    o["flow"] = strv("flow")
    if o["flow"] not in ("", "xtls-rprx-vision"):
        raise Err("flow نامعتبر است")
    if o["flow"] and not (t == "tcp" and sec in ("tls", "reality")):
        o["flow"] = ""          # Vision فقط روی TCP + TLS/Reality معنی دارد
    o["packet_encoding"] = strv("packet_encoding")
    if o["packet_encoding"] not in ("", "xudp", "packet"):
        raise Err("packetEncoding نامعتبر است")
    if proto == "trojan":
        o["flow"], o["packet_encoding"] = "", ""      # Trojan نه flow دارد نه packetEncoding
    o["fp"] = strv("fp")
    if o["fp"] not in XRAY_FP:
        raise Err("fingerprint نامعتبر است")
    for k in ("path", "host", "service_name", "authority", "kcp_seed"):
        o[k] = oneline(strv(k))[:200]
    if t in ("ws", "httpupgrade", "xhttp") or (t == "tcp" and strv("tcp_header") == "http"):
        o["path"] = o["path"] or "/"
        if not o["path"].startswith("/"):
            raise Err("Path باید با / شروع شود")
    if o["host"] and not re.fullmatch(r"[A-Za-z0-9.\-,:_]{1,200}", o["host"]):
        raise Err("Host نامعتبر است")
    o["tcp_header"] = strv("tcp_header") or "none"
    if o["tcp_header"] not in ("none", "http"):
        raise Err("header تی‌سی‌پی نامعتبر است")
    o["kcp_header"] = strv("kcp_header") or "none"
    if o["kcp_header"] not in ("none", "srtp", "utp", "wechat-video", "dtls", "wireguard"):
        raise Err("header mKCP نامعتبر است")
    o["xhttp_mode"] = strv("xhttp_mode") or "auto"
    if o["xhttp_mode"] not in ("auto", "packet-up", "stream-up", "stream-one"):
        raise Err("حالت xHTTP نامعتبر است")
    o["multi_mode"] = flag("multi_mode")
    if t == "grpc" and not o["service_name"]:
        o["service_name"] = "grpc-" + secrets.token_hex(3)
    pki = pki_of(cur) if cur else {}
    regen = bool(d.get("regen_keys"))
    # --- TLS ---
    o["tls_mode"] = strv("tls_mode") or "panel"
    o["sni"] = strv("sni")
    o["alpn"] = ",".join(_comma(g("alpn")))
    o["min_ver"] = strv("min_ver") or "1.2"
    o["reject_sni"] = flag("reject_sni")
    o["allow_insecure"] = flag("allow_insecure")
    if o["sni"] and not re.fullmatch(r"[A-Za-z0-9.\-]{1,253}", o["sni"]):
        raise Err("SNI نامعتبر است")
    if o["min_ver"] not in ("1.0", "1.1", "1.2", "1.3"):
        raise Err("حداقل نسخه TLS نامعتبر است")
    for a in _comma(o["alpn"]):
        if a not in ("h3", "h2", "http/1.1"):
            raise Err("ALPN فقط h3 و h2 و http/1.1 می‌تواند باشد")
    if sec == "tls":
        if o["tls_mode"] not in ("panel", "files", "self"):
            raise Err("منبع گواهی نامعتبر است")
        if o["tls_mode"] == "panel":
            if not (setting("tls_cert") and setting("tls_key")):
                raise Err("گواهی پنل تنظیم نشده؛ از منوی sepipanel بخش Domain & SSL گواهی بگیرید یا «فایل گواهی» / «خودامضا» را انتخاب کنید")
        elif o["tls_mode"] == "files":
            o["tls_cert"], o["tls_key"] = strv("tls_cert"), strv("tls_key")
            for p_ in (o["tls_cert"], o["tls_key"]):
                if not p_.startswith("/") or (not nid and not os.path.isfile(p_)):      # روی نود، مسیر فایل مالِ خود نود است
                    raise Err(f"فایل گواهی روی سرور پیدا نشد: {p_ or '(خالی)'}")
        else:
            cn = o["sni"] or (cur["endpoint"] if cur and cur["endpoint"] else "") or "localhost"
            if regen or not pki.get("tls_crt") or pki.get("tls_cn") != cn:
                crt, key = _selfsigned(cn, ("IP:" if _is_ip(cn) else "DNS:") + cn.strip("[]"))
                pki["tls_crt"], pki["tls_key"], pki["tls_cn"] = crt, key, cn
                pki["tls_pcs"] = hashlib.sha256(ssl.PEM_cert_to_DER_cert(crt)).hexdigest()
            o["allow_insecure"] = 0       # Verify the certificate pin on supported clients.
    # --- Reality ---
    o["reality_dest"], o["server_names"], o["spider_x"] = strv("reality_dest"), "", strv("spider_x") or "/"
    if sec == "reality":
        dest = o["reality_dest"] or "www.microsoft.com:443"
        m = re.fullmatch(r"([A-Za-z0-9.\-\[\]:]+?)(?::(\d{1,5}))?", dest)
        if not m or (m.group(2) and not 1 <= int(m.group(2)) <= 65535):
            raise Err("Dest نامعتبر است (مثال www.microsoft.com:443)")
        o["reality_dest"] = dest if m.group(2) else dest + ":443"
        names = _comma(g("server_names")) or [m.group(1)]
        for n_ in names:
            if not re.fullmatch(r"(\*\.)?[A-Za-z0-9.\-]{1,253}", n_):
                raise Err(f"SNI «{n_}» نامعتبر است")
        o["server_names"] = ",".join(names)
        sids = _comma(g("short_ids")) or [gen_short_id()]
        for s_ in sids:
            if s_ != "" and not re.fullmatch(r"([0-9a-fA-F]{2}){1,8}", s_):
                raise Err("Short ID باید hex با تعداد زوج کاراکتر و حداکثر ۱۶ کاراکتر باشد")
        o["short_ids"] = ",".join(sids)
        want_priv = str(xv.get("reality_priv") or "").strip()
        if want_priv or regen or not pki.get("reality_priv"):
            pki["reality_priv"], o["reality_pub"] = reality_keypair(want_priv)
        else:
            o["reality_pub"] = old.get("reality_pub") or reality_keypair(pki["reality_priv"])[1]
        if not o["fp"]:
            o["fp"] = "chrome"
    # --- fallback ---
    o["fallback_dest"] = strv("fallback_dest") if t == "tcp" and sec == "tls" else ""
    if o["fallback_dest"]:
        fd = o["fallback_dest"]
        if not re.fullmatch(r"/[A-Za-z0-9./_-]{1,255}", fd) and not _fallback_port(fd):
            raise Err("Fallback dest نامعتبر است (مثلاً 80 یا 127.0.0.1:8080)")
    o["fallback_xver"] = num(g("fallback_xver"), 0, 0, 2, "xver")
    o["sniffing"], o["route_only"] = flag("sniffing"), flag("route_only")
    o["block_bt"], o["block_private"], o["tfo"] = flag("block_bt"), flag("block_private"), flag("tfo")
    o["custom_sub"] = flag("custom_sub")
    o["domain_strategy"] = strv("domain_strategy") or "AsIs"
    if o["domain_strategy"] not in ("AsIs", "UseIP", "UseIPv4", "UseIPv6"):
        raise Err("domainStrategy نامعتبر است")
    _parse_xray_options(o, g, strv, flag)
    _parse_exit(o, strv, nid)
    ex = str(g("extra_stream") or "").strip()
    if ex:
        try:
            j = json.loads(ex)
            assert isinstance(j, dict)
        except Exception:
            raise Err("JSON اضافهٔ streamSettings معتبر نیست (باید یک آبجکت JSON باشد)")
        o["extra_stream"] = json.dumps(j, ensure_ascii=False)
    ep = str(d.get("endpoint", "") or "").strip()
    if ep and not re.fullmatch(r"[A-Za-z0-9.\-:\[\]_]+", ep):
        raise Err("آدرس Endpoint نامعتبر است")
    hosts = arvan_hosts(strv("arvan_hosts"))
    if hosts:
        if sec != "tls" or t not in ("ws", "xhttp", "httpupgrade", "grpc"):
            raise Err("برای CDN از TLS با WS، XHTTP، HTTPUpgrade یا gRPC استفاده کنید")
        if o["tls_mode"] == "self" or o["allow_insecure"] or ex:
            raise Err("گواهی معتبر پنل یا فایل TLS لازم است؛ حالت ناامن و stream اضافی را خاموش کنید")
        if o["host"] or o["authority"] or o["sni"]:
            raise Err("در حالت آروان Host و Authority و SNI را خالی بگذارید؛ برای هر دامنه خودکار ساخته می‌شوند")
        if t == "grpc" and not o["service_name"]:
            raise Err("نام سرویس gRPC لازم است")
        if t != "grpc" and not re.fullmatch(r"/[A-Za-z0-9._~/-]*", o["path"]):
            raise Err("برای CDN مسیر ساده بدون فاصله و پارامتر انتخاب کنید")
        if not nid or o["tls_mode"] == "panel":
            cert, key = ((setting("tls_cert"), setting("tls_key")) if o["tls_mode"] == "panel"
                         else (o["tls_cert"], o["tls_key"]))
            try:
                ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER).load_cert_chain(cert, key, password="")
            except (OSError, ValueError):
                raise Err("فایل گواهی و کلید TLS مبدأ خوانا یا منطبق نیستند") from None
        o["arvan_hosts"] = ",".join(hosts)
        o["alpn"] = arvan_alpn(t)
    return dict(proto=proto, psk="", obf="", ovpn="", pki=json.dumps(pki), xcfg=json.dumps(o, ensure_ascii=False),
                exclude_sub=1 if d.get("exclude_sub") else 0, name=name, remark=oneline(d.get("remark"))[:100],
                port=port, private_key="", public_key="", address4="0.0.0.0/32", address6="", endpoint=ep,
                endpoint_port=num(d.get("endpoint_port"), 0, 0, 65535, "پورت Endpoint"), dns="", mtu=0, table_="", fwmark="",
                pre_up="", post_up="", pre_down="", post_down="", auto_rules=1 if d.get("auto_rules") else 0, nat_iface="",
                use_psk=0, client_allowed_ips="0.0.0.0/0, ::/0", client_keepalive=0, client_mtu=0)


SS_METHODS = {"2022-blake3-aes-128-gcm": 16, "2022-blake3-aes-256-gcm": 32, "aes-128-gcm": 0, "aes-256-gcm": 0,
              "chacha20-ietf-poly1305": 0, "xchacha20-ietf-poly1305": 0}      # مقدار = طول کلید 2022 (۰ = AEAD قدیمی)


def ss_rand_key(method):
    n = SS_METHODS.get(method, 0)
    return base64.b64encode(secrets.token_bytes(n)).decode() if n else secrets.token_urlsafe(16)


def parse_ss(d, cur=None):
    cid = cur["id"] if cur else 0
    nid = _ib_node(d, cur)
    name = str(d.get("name", "")).strip()
    if not re.fullmatch(r"[A-Za-z0-9_=+.\-]{1,15}", name):
        raise Err("نام اینباند باید ۱ تا ۱۵ حرف انگلیسی/عدد/_ - . باشد")
    if q("SELECT 1 FROM inbounds WHERE name=? AND id!=?", (name, cid), True):
        raise Err("این نام قبلاً استفاده شده")
    port = num(d.get("port"), 0, 1, 65535, "پورت")
    if not port:
        raise Err("پورت لازم است")
    xv = d.get("xcfg") or {}
    old = xcfg_of(cur) if cur else dict(XRAY_DEFAULT)
    g = lambda k: xv.get(k, old.get(k, XRAY_DEFAULT[k]))
    strv = lambda k: str(g(k) if g(k) is not None else "").strip()
    flag = lambda k: 1 if g(k) in (True, 1, "1", "true", "on") else 0
    o = dict(XRAY_DEFAULT)
    o["transport"], o["security"], o["flow"] = "tcp", "none", ""
    o["ss_method"] = strv("ss_method") or "2022-blake3-aes-128-gcm"
    if o["ss_method"] not in SS_METHODS:
        raise Err("متد رمزنگاری Shadowsocks نامعتبر است")
    o["ss_network"] = strv("ss_network") or "tcp,udp"
    if o["ss_network"] not in ("tcp,udp", "tcp", "udp"):
        raise Err("شبکه Shadowsocks باید tcp,udp یا tcp یا udp باشد")
    if cur and o["ss_method"] != old.get("ss_method") and q("SELECT 1 FROM client_inbound WHERE inbound_id=?", (cid,), True):
        raise Err("تا وقتی کلاینت دارد، متد رمزنگاری قابل تغییر نیست (کلید هر کلاینت به متد وابسته است)")
    pp = num(setting("panel_port"), PANEL_PORT, 1, 65535, "پورت پنل")
    nets = o["ss_network"].split(",")
    if "tcp" in nets and port == pp and not nid:
        raise Err("این پورت را خود پنل استفاده می‌کند")
    if tor_port_clash(port, nid):
        raise Err("این پورت برای Tor یا WARP (محلی) رزرو شده؛ پورت دیگری انتخاب کنید")
    for r in q("SELECT * FROM inbounds WHERE id!=? AND port=? AND COALESCE(node_id,0)=?", (cid, port, nid)):
        for net in nets:
            if net in ib_nets(r):
                raise Err(f"پورت {port}/{net} برای اینباند «{r['name']}» استفاده شده")
    if not nid and "udp" in nets and port in (500, 4500, 1701) and q("SELECT 1 FROM inbounds WHERE proto='l2tp'", (), True):
        raise Err("پورت‌های 500، 4500 و 1701 برای L2TP رزرو است")
    lst = strv("listen") or "0.0.0.0"
    try:
        ipaddress.ip_address(lst)
    except ValueError:
        raise Err("آدرس listen باید IP معتبر باشد (0.0.0.0 یا ::)")
    o["listen"] = lst
    o["sniffing"], o["route_only"] = flag("sniffing"), flag("route_only")
    o["block_bt"], o["block_private"], o["tfo"] = flag("block_bt"), flag("block_private"), flag("tfo")
    o["custom_sub"] = flag("custom_sub")
    o["domain_strategy"] = strv("domain_strategy") or "AsIs"
    if o["domain_strategy"] not in ("AsIs", "UseIP", "UseIPv4", "UseIPv6"):
        raise Err("domainStrategy نامعتبر است")
    _parse_xray_options(o, g, strv, flag)
    _parse_exit(o, strv, nid)
    pki = pki_of(cur) if cur else {}
    n_key = SS_METHODS[o["ss_method"]]
    if n_key:           # Shadowsocks 2022: کلید سرور (هر کلاینت کلید خودش را دارد)
        try:
            ok_key = len(base64.b64decode(pki.get("ss_key", ""))) == n_key
        except Exception:
            ok_key = False
        if d.get("regen_keys") or not ok_key:
            pki["ss_key"] = ss_rand_key(o["ss_method"])
    else:
        pki["ss_key"] = ""
    ep = str(d.get("endpoint", "") or "").strip()
    if ep and not re.fullmatch(r"[A-Za-z0-9.\-:\[\]_]+", ep):
        raise Err("آدرس Endpoint نامعتبر است")
    return dict(proto="ss", psk="", obf="", ovpn="", pki=json.dumps(pki), xcfg=json.dumps(o, ensure_ascii=False),
                exclude_sub=1 if d.get("exclude_sub") else 0, name=name, remark=oneline(d.get("remark"))[:100],
                port=port, private_key="", public_key="", address4="0.0.0.0/32", address6="", endpoint=ep,
                endpoint_port=num(d.get("endpoint_port"), 0, 0, 65535, "پورت Endpoint"), dns="", mtu=0, table_="", fwmark="",
                pre_up="", post_up="", pre_down="", post_down="", auto_rules=1 if d.get("auto_rules") else 0, nat_iface="",
                use_psk=0, client_allowed_ips="0.0.0.0/0, ::/0", client_keepalive=0, client_mtu=0)


def _deep_merge(a, b):
    for k, v in b.items():
        if isinstance(v, dict) and isinstance(a.get(k), dict):
            _deep_merge(a[k], v)
        else:
            a[k] = v
    return a


# ------------------------------ Tor (چند لوکیشن روی همین سرور، بدون سرور دوم) ------------------------------
# هر کشور = یک نمونهٔ Tor جدا (سرویس sepipanel-tor@<cc>) با ExitNodes {cc} و StrictNodes
# اینباندهای Xray می‌توانند «خروجی Tor (کشور ...)» داشته باشند: ترافیک کاربر ← Xray ← SOCKS محلی Tor ← خروج از آن کشور
TOR_DIR = "/etc/tor/sepipanel"          # داخل مسیرهای مجاز AppArmor خود Tor (/etc/tor و /var/lib/tor)
TOR_DATA = "/var/lib/tor/sepipanel"
TOR_UNIT = "/etc/systemd/system/sepipanel-tor@.service"
TOR_PORT0 = 20000                 # پورت SOCKS هر کشور: 20000 + 2*شمارهٔ کشور (فقط روی 127.0.0.1)؛ پورت بعدی هم رزرو است
TOR_DOH = "https://1.1.1.1/dns-query"      # DNS کاربران از مسیر Tor و با DoH (روی 443 همیشه از خروجی‌ها عبور می‌کند)
TOR_LOCK = threading.RLock()
TOR_JOBS = collections.OrderedDict()
TOR_SCAN = {"state": "idle", "ts": 0, "err": "", "data": []}
TOR_COUNTRIES = [
    ("de", "آلمان"), ("nl", "هلند"), ("fr", "فرانسه"), ("us", "آمریکا"), ("gb", "انگلستان"), ("se", "سوئد"),
    ("ch", "سوئیس"), ("at", "اتریش"), ("ca", "کانادا"), ("fi", "فنلاند"), ("no", "نروژ"), ("dk", "دانمارک"),
    ("ro", "رومانی"), ("pl", "لهستان"), ("cz", "چک"), ("lu", "لوکزامبورگ"), ("ua", "اوکراین"), ("is", "ایسلند"),
    ("ie", "ایرلند"), ("es", "اسپانیا"), ("it", "ایتالیا"), ("be", "بلژیک"), ("pt", "پرتغال"), ("bg", "بلغارستان"),
    ("md", "مولداوی"), ("rs", "صربستان"), ("ee", "استونی"), ("lv", "لتونی"), ("lt", "لیتوانی"), ("hu", "مجارستان"),
    ("sk", "اسلواکی"), ("si", "اسلوونی"), ("hr", "کرواسی"), ("gr", "یونان"), ("al", "آلبانی"), ("ru", "روسیه"),
    ("tr", "ترکیه"), ("by", "بلاروس"), ("il", "اسرائیل"), ("ae", "امارات"), ("jp", "ژاپن"), ("sg", "سنگاپور"),
    ("hk", "هنگ‌کنگ"), ("kr", "کره جنوبی"), ("tw", "تایوان"), ("in", "هند"), ("th", "تایلند"), ("my", "مالزی"),
    ("id", "اندونزی"), ("au", "استرالیا"), ("nz", "نیوزیلند"), ("br", "برزیل"), ("ar", "آرژانتین"), ("cl", "شیلی"),
    ("mx", "مکزیک"), ("za", "آفریقای جنوبی"),
]
_TOR_NAMES = dict(TOR_COUNTRIES)
_db.execute("CREATE TABLE IF NOT EXISTS tor_locs(cc TEXT PRIMARY KEY, port INTEGER NOT NULL, pinned INTEGER DEFAULT 0, created INTEGER)")


def tor_cc_ok(cc):
    return bool(re.fullmatch(r"[a-z]{2}", str(cc or "")))


def tor_flag(cc):
    return "".join(chr(0x1F1E6 + ord(c) - 97) for c in cc) if tor_cc_ok(cc) else ""


def tor_name(cc):
    return _TOR_NAMES.get(cc, cc.upper())


def tor_exit_of(o):
    """کد کشورِ خروجی Tor یک xcfg (یا '' اگر خروجی مستقیم است)"""
    m = re.fullmatch(r"tor:([a-z]{2})", str((o or {}).get("exit") or ""))
    return m.group(1) if m else ""


def tor_is_exit(ib):
    return is_vless(ib) and bool(tor_exit_of(xcfg_of(ib)))


def _parse_exit(o, strv, nid):
    """فیلد «خروجی» اینباند Xray: '' = مستقیم، 'tor:de' = از طریق Tor با خروج از آلمان"""
    ex = strv("exit")
    o["exit"] = ""
    if not ex:
        return
    if ex == "warp":
        if nid:
            raise Err("WARP فقط روی سرور محلی فعال است")
        warp_port_check()
        o["exit"] = ex
        return
    if not re.fullmatch(r"tor:[a-z]{2}", ex):
        raise Err("خروجی نامعتبر است")
    if nid:
        raise Err("خروجی Tor فعلاً فقط برای اینباندهای «این سرور» کار می‌کند، نه روی نودها")
    o["exit"] = ex
    o["sniffing"], o["route_only"], o["block_bt"] = 1, 0, 1      # نام دامنه باید به Tor برسد؛ BitTorrent روی Tor ممنوع (به شبکه آسیب می‌زند)


def tor_row(cc):
    return q("SELECT * FROM tor_locs WHERE cc=?", (cc,), True)


def tor_ports(cc):
    r = tor_row(cc)
    p = r["port"] if r else TOR_PORT0 + ((ord(cc[0]) - 97) * 26 + (ord(cc[1]) - 97)) * 2
    return p, p + 1


def tor_port_clash(port, nid=0):
    """پورت‌های محلی Tor را اینباند جدید نباید بگیرد"""
    if nid:
        return False
    if port == WARP_PORT:
        return True
    return any(port in (r["port"], r["port"] + 1) for r in q("SELECT port FROM tor_locs"))


def _bindable(p):
    for kind in (socket.SOCK_STREAM, socket.SOCK_DGRAM):
        s_ = socket.socket(socket.AF_INET, kind)
        try:
            s_.bind(("127.0.0.1", p))
        except OSError:
            return False
        finally:
            s_.close()
    return True


def tor_alloc_port(cc):
    used = {r["port"] for r in q("SELECT port FROM inbounds")}
    used.add(num(setting("panel_port"), PANEL_PORT, 1, 65535, "پورت پنل"))
    for r in q("SELECT port FROM tor_locs"):
        used |= {r["port"], r["port"] + 1}
    used.update(_api_ports(0))
    used.add(WARP_PORT)
    p = tor_ports(cc)[0]
    for _ in range(3000):
        if p not in used and p + 1 not in used and _bindable(p) and _bindable(p + 1):
            return p
        p += 2
        if p > 60000:
            p = 22000
    raise Err("پورت آزاد برای Tor پیدا نشد")


def tor_bin():
    return shutil.which("tor")


def tor_user():
    for u in ("debian-tor", "_tor", "tor"):
        if run(["id", "-u", u], timeout=5)[0] == 0:
            return u
    return "root"


def ensure_tor():
    """نصب Tor (فقط Ubuntu/Debian). برمی‌گرداند: رشتهٔ خطا یا ''"""
    if tor_bin():
        return ""
    if not shutil.which("apt-get"):
        return "نصب خودکار Tor فقط روی Ubuntu/Debian ممکن است؛ tor و tor-geoipdb را دستی نصب کنید"
    rc, o, e = run(["bash", "-c", "export DEBIAN_FRONTEND=noninteractive; apt-get update -y >/dev/null 2>&1; "
                    "apt-get install -y tor tor-geoipdb 2>&1 | tail -4"], timeout=480)
    if not tor_bin():
        return f"نصب Tor ناموفق بود ({(o or e).strip()[-220:]}). دستی نصب کنید: apt install tor tor-geoipdb"
    # سرویس پیش‌فرض Tor (SOCKS 9050) لازم نیست و رم می‌خورد
    run(["systemctl", "disable", "--now", "tor@default"], timeout=40)
    run(["systemctl", "disable", "--now", "tor"], timeout=40)
    return ""


def tor_obfs4_bin():
    b = shutil.which("obfs4proxy") or shutil.which("lyrebird")
    if b:
        return b
    run(["bash", "-c", "export DEBIAN_FRONTEND=noninteractive; apt-get install -y obfs4proxy >/dev/null 2>&1 || "
        "apt-get install -y lyrebird >/dev/null 2>&1"], timeout=240)
    return shutil.which("obfs4proxy") or shutil.which("lyrebird") or ""


_BR_RE = re.compile(r"(obfs4\s+)?(\[[0-9a-fA-F:]+\]|[0-9]{1,3}(\.[0-9]{1,3}){3}):\d{1,5}(\s+[0-9A-Fa-f]{40})?(\s+[A-Za-z0-9_\-]+=[^\s]+)*")


def parse_bridges(txt):
    """فقط bridge ساده و obfs4؛ هر خط یک bridge. (جلوگیری از تزریق دستور داخل torrc)"""
    out = []
    for ln in str(txt or "").splitlines():
        ln = re.sub(r"\s+", " ", ln.strip())
        if not ln or ln.startswith("#"):
            continue
        if ln.lower().startswith("bridge "):
            ln = ln[7:].strip()
        if not _BR_RE.fullmatch(ln) or len(ln) > 400:
            raise Err(f"Bridge نامعتبر است (فقط obfs4 یا bridge ساده پشتیبانی می‌شود): {ln[:60]}")
        address = ln.split()[1 if ln.startswith("obfs4 ") else 0]
        host, _, port = address.rpartition(":")
        if not _is_ip(host) or not 1 <= int(port) <= 65535:
            raise Err("نشانی یا پورت Bridge معتبر نیست")
        out.append(ln)
    if len(out) > 20:
        raise Err("حداکثر ۲۰ bridge")
    return out


def tor_bridges():
    try:
        return parse_bridges(setting("tor_bridges", ""))
    except Err:
        return []


def tor_torrc(cc, port):
    L = [f"DataDirectory {TOR_DATA}/{cc}", f"SocksPort 127.0.0.1:{port}",
         "SocksPolicy accept 127.0.0.1", "SocksPolicy reject *",
         "ExitNodes {%s}" % cc, "StrictNodes 1", "ClientOnly 1", "AvoidDiskWrites 1",
         "ConnectionPadding 0", "CircuitPadding 0", "Log notice stdout"]
    br = tor_bridges()
    if br:
        L.append("UseBridges 1")
        if any(b.lower().startswith("obfs4") for b in br):
            ob = tor_obfs4_bin()
            if not ob:
                raise Err("برای bridge از نوع obfs4 باید obfs4proxy (یا lyrebird) نصب باشد: apt install obfs4proxy")
            L.append(f"ClientTransportPlugin obfs4 exec {ob}")
        L += [f"Bridge {b}" for b in br]
    return "\n".join(L) + "\n"


def tor_unit_text(user, b):
    return f"""[Unit]
Description=SepiPanel Tor (%i)
After=network-online.target
Wants=network-online.target

[Service]
Type=simple
User={user}
ExecStart={b} -f {TOR_DIR}/%i/torrc
Restart=on-failure
RestartSec=5
LimitNOFILE=65536
NoNewPrivileges=yes
PrivateTmp=yes

[Install]
WantedBy=multi-user.target
"""


def tor_unit(cc):
    return f"sepipanel-tor@{cc}"


def tor_active(cc):
    return run(["systemctl", "is-active", "--quiet", tor_unit(cc)], timeout=8)[0] == 0


def tor_boot(cc):
    """درصد Bootstrap از لاگ سرویس (۱۰۰ = آماده)"""
    rc, out, _ = run(["journalctl", "-u", tor_unit(cc), "-n", "300", "--no-pager", "-o", "cat"], timeout=10)
    m = re.findall(r"Bootstrapped (\d+)%", out or "")
    return int(m[-1]) if m else 0


def tor_ensure(cc, pinned=False):
    """لوکیشن Tor این کشور را نصب/ساخت/اجرا می‌کند. برمی‌گرداند: رشتهٔ خطا یا ''"""
    if not tor_cc_ok(cc):
        return "کد کشور نامعتبر است"
    with TOR_LOCK:
        e = ensure_tor()
        if e:
            return e
        try:
            r = tor_row(cc)
            if not r:
                x("INSERT INTO tor_locs(cc,port,pinned,created) VALUES(?,?,?,?)", (cc, tor_alloc_port(cc), 1 if pinned else 0, now()))
                r = tor_row(cc)
            elif pinned and not r["pinned"]:
                x("UPDATE tor_locs SET pinned=1 WHERE cc=?", (cc,))
            user, port = tor_user(), r["port"]
            torrc = tor_torrc(cc, port)
        except Err as ex:
            return str(ex)
        dd = f"{TOR_DATA}/{cc}"
        os.makedirs(TOR_DATA, exist_ok=True)
        os.makedirs(dd, exist_ok=True)
        os.chmod(dd, 0o700)
        try:
            shutil.chown(dd, user=user)
        except Exception:
            pass
        changed = write_file(f"{TOR_DIR}/{cc}/torrc", torrc, 0o644, backup=False)
        for d_ in (TOR_DIR, f"{TOR_DIR}/{cc}"):      # کاربر tor باید بتواند torrc را بخواند
            try:
                os.chmod(d_, 0o755)
            except OSError:
                pass
        u_changed = write_file(TOR_UNIT, tor_unit_text(user, tor_bin()), 0o644, backup=False)
        if u_changed:
            run(["systemctl", "daemon-reload"], timeout=20)
        unit = tor_unit(cc)
        if changed or u_changed or not tor_active(cc):
            run(["systemctl", "enable", unit], timeout=20)
            rc, _, err = run(["systemctl", "restart", unit], timeout=40)
            if rc != 0:
                return f"Tor ({tor_name(cc)}) اجرا نشد — {err.strip()[-200:]} (journalctl -u {unit} -e)"
    return ""


def tor_users(cc):
    return [r["name"] for r in q("SELECT * FROM inbounds WHERE proto IN ('vless','ss','trojan') ORDER BY id")
            if tor_exit_of(xcfg_of(r)) == cc]


def tor_remove(cc):
    with TOR_LOCK:
        run(["systemctl", "disable", "--now", tor_unit(cc)], timeout=40)
        shutil.rmtree(f"{TOR_DIR}/{cc}", ignore_errors=True)
        shutil.rmtree(f"{TOR_DATA}/{cc}", ignore_errors=True)
        x("DELETE FROM tor_locs WHERE cc=?", (cc,))


def tor_gc():
    """لوکیشن‌هایی که نه اینباندی از آن‌ها استفاده می‌کند و نه دستی فعال شده‌اند، پاک می‌شوند (آزاد شدن رم)"""
    with TOR_LOCK:
        for r in q("SELECT * FROM tor_locs WHERE pinned=0"):
            if not tor_users(r["cc"]):
                tor_remove(r["cc"])


def tor_gc_safe():
    try:
        tor_gc()
    except Exception:
        log.exception("tor_gc")


def _recvn(s, n):
    b = b""
    while len(b) < n:
        c = s.recv(n - len(b))
        if not c:
            raise Err("اتصال SOCKS بسته شد")
        b += c
    return b


def tor_socks_connect(port, host, dport, timeout=30):
    s = socket.create_connection(("127.0.0.1", port), timeout=timeout)
    try:
        s.settimeout(timeout)
        s.sendall(b"\x05\x01\x00")
        if _recvn(s, 2) != b"\x05\x00":
            raise Err("پاسخ SOCKS نامعتبر")
        h = host.encode()
        s.sendall(b"\x05\x01\x00\x03" + bytes([len(h)]) + h + dport.to_bytes(2, "big"))
        hd = _recvn(s, 4)
        if hd[1] != 0:
            raise Err({4: "مقصد در دسترس نیست", 5: "اتصال رد شد", 6: "TTL تمام شد"}.get(hd[1], f"خطای SOCKS {hd[1]} (مدار Tor ساخته نشد؟)"))
        _recvn(s, {1: 4, 4: 16}.get(hd[3], 0) + (_recvn(s, 1)[0] if hd[3] == 3 else 0) + 2)
        return s
    except Exception:
        s.close()
        raise


def tor_probe(port):
    """پینگ واقعی از مسیر Tor + آی‌پی خروجی"""
    host, out = "check.torproject.org", {"ok": False}
    t0 = time.time()
    try:
        tor_socks_connect(port, host, 443).close()
    except Exception as e:
        out["error"] = str(e)[:160] or "اتصال از مسیر Tor ممکن نشد"
        return out
    first, ms = int((time.time() - t0) * 1000), []
    for _ in range(3):
        t1 = time.time()
        try:
            tor_socks_connect(port, host, 443, 20).close()
            ms.append(int((time.time() - t1) * 1000))
        except Exception:
            pass
    ip = ""
    try:
        s = tor_socks_connect(port, host, 443, 25)
        ss = ssl.create_default_context().wrap_socket(s, server_hostname=host)
        ss.sendall(b"GET /api/ip HTTP/1.1\r\nHost: check.torproject.org\r\nConnection: close\r\nUser-Agent: sepipanel\r\n\r\n")
        data = b""
        while len(data) < 8192:
            c = ss.recv(2048)
            if not c:
                break
            data += c
        ss.close()
        m = re.search(rb"\{.*\}", data, re.S)
        j = json.loads(m.group(0)) if m else {}
        ip = str(j.get("IP") or "")
        out["is_tor"] = bool(j.get("IsTor"))
    except Exception:
        pass
    ms.sort()
    out.update(ok=True, first_ms=first, ms=ms[len(ms) // 2] if ms else first, ip=ip)
    return out


def tor_loc_info(r, deep=True):
    cc = r["cc"]
    d = dict(cc=cc, name=tor_name(cc), flag=tor_flag(cc), port=r["port"], pinned=r["pinned"], users=tor_users(cc))
    if deep:
        d["running"] = tor_active(cc)
        d["boot"] = tor_boot(cc) if d["running"] else 0
    return d


def tor_brief():
    return dict(countries=[[c, n, tor_flag(c)] for c, n in TOR_COUNTRIES])


# ---- اسکن کشورها: تعداد خروجی‌ها + پینگ تقریبی (TCP از این سرور تا خروجی‌های هر کشور) ----
ONIONOO = ("https://onionoo.torproject.org/details?type=relay&running=true&flag=Exit"
           "&fields=country,or_addresses,exit_probability,exit_policy_summary")


def _port_in(spec, p):
    for it in spec or []:
        a, _, b = str(it).partition("-")
        try:
            if int(a) <= p <= int(b or a):
                return True
        except ValueError:
            pass
    return False


def _exit_allows(ps, p):
    if not isinstance(ps, dict):
        return True
    if "accept" in ps:
        return _port_in(ps["accept"], p)
    if "reject" in ps:
        return not _port_in(ps["reject"], p)
    return True


def _tcp_ms(addr, timeout=3.0):
    host, _, port = addr.rpartition(":")
    host = host.strip("[]")
    t0 = time.time()
    try:
        socket.create_connection((host, int(port)), timeout=timeout).close()
    except Exception:
        return None
    return int((time.time() - t0) * 1000)


def tor_scan_calc(relays):
    """relays: لیست آبجکت‌های Onionoo ← لیست کشورها با تعداد خروجی، سهم و پینگ تقریبی"""
    by = {}
    for r in relays:
        cc = str(r.get("country") or "").lower()
        if not tor_cc_ok(cc) or not _exit_allows(r.get("exit_policy_summary"), 443):
            continue
        v4 = next((a for a in (r.get("or_addresses") or []) if not str(a).startswith("[")), "")
        by.setdefault(cc, []).append((float(r.get("exit_probability") or 0), v4))
    jobs = []
    for cc, lst in by.items():
        lst.sort(reverse=True)
        jobs += [(cc, a) for _, a in [t for t in lst if t[1]][:6]]
    ping = {}
    if jobs:
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(max_workers=40) as ex:
            for (cc, _), ms in zip(jobs, ex.map(lambda j: _tcp_ms(j[1]), jobs)):
                if ms is not None:
                    ping.setdefault(cc, []).append(ms)
    out = []
    for cc, lst in by.items():
        pm = sorted(ping.get(cc, []))
        out.append(dict(cc=cc, name=tor_name(cc), flag=tor_flag(cc), exits=len(lst),
                        share=round(sum(t[0] for t in lst) * 100, 2), ping=pm[len(pm) // 2] if pm else None))
    out.sort(key=lambda d: (d["ping"] is None, d["ping"] or 0, -d["exits"]))
    return out


def tor_scan_job():
    try:
        req = urllib.request.Request(ONIONOO, headers={"User-Agent": "sepipanel"})
        with urllib.request.urlopen(req, timeout=45) as r:
            relays = json.loads(r.read().decode("utf-8", "replace")).get("relays") or []
        data = tor_scan_calc(relays)
        TOR_SCAN.update(state="done", ts=now(), err="" if data else "لیست خروجی‌ها خالی بود", data=data)
        set_setting("tor_scan", json.dumps({"ts": TOR_SCAN["ts"], "data": data}, ensure_ascii=False))
    except Exception as e:
        TOR_SCAN.update(state="error", err=f"اتصال به Onionoo ممکن نشد: {str(e)[:120]}")


def tor_scan_start():
    with TOR_LOCK:
        if TOR_SCAN["state"] == "run":
            return
        TOR_SCAN["state"] = "run"
    threading.Thread(target=tor_scan_job, daemon=True).start()


def tor_scan_load():
    if not TOR_SCAN["data"]:
        try:
            j = json.loads(setting("tor_scan", "") or "{}")
            if j.get("data"):
                TOR_SCAN.update(ts=j.get("ts", 0), data=j["data"])
        except Exception:
            pass


def tor_job_start(fn, *a):
    """کار طولانی (نصب Tor، بالا آمدن، تست) در ترد جدا؛ نتیجه با GET /api/tor/job/<id>"""
    jid = secrets.token_hex(6)
    j = {"state": "run", "error": "", "res": None, "msg": ""}
    TOR_JOBS[jid] = j
    while len(TOR_JOBS) > 30:
        TOR_JOBS.popitem(last=False)

    def work():
        try:
            j["res"] = fn(j, *a)
            j["state"] = "done"
        except Exception as e:
            j["error"], j["state"] = str(e)[:300], "error"
    threading.Thread(target=work, daemon=True).start()
    return jid


def _job_enable(j, cc):
    j["msg"] = "نصب و راه‌اندازی Tor…"
    e = tor_ensure(cc, pinned=True)
    if e:
        raise Err(e)
    return {}


def _job_restart(j, cc):
    j["msg"] = "ری‌استارت Tor…"
    if not tor_row(cc):
        raise Err("این لوکیشن فعال نیست")
    run(["systemctl", "restart", tor_unit(cc)], timeout=40)
    return {}


def _job_test(j, cc):
    """تست پینگ واقعی: اگر کشور فعال نبود موقت بالا می‌آید و بعد از تست اگر کسی استفاده نمی‌کرد پاک می‌شود"""
    j["msg"] = "بالا آوردن Tor…"
    e = tor_ensure(cc)
    if e:
        raise Err(e)
    try:
        t_end = time.time() + 120
        while time.time() < t_end:
            b = tor_boot(cc)
            j["msg"] = f"اتصال به شبکه Tor… {b}٪"
            if b >= 100:
                break
            time.sleep(2)
        else:
            raise Err("Tor تا ۲ دقیقه آماده نشد (اگر سرور در کشوری است که Tor فیلتر است، در تب Tor «Bridge» اضافه کنید؛ یا آن کشور خروجی کافی ندارد)")
        j["msg"] = "تست اتصال از مسیر Tor…"
        res = tor_probe(tor_ports(cc)[0])
        if not res.get("ok"):
            raise Err(res.get("error") or "تست ناموفق بود")
        return res
    finally:
        tor_gc()


def _job_bridges(j):
    j["msg"] = "اعمال Bridge روی همهٔ لوکیشن‌ها…"
    errs = []
    for r in q("SELECT cc FROM tor_locs"):
        e = tor_ensure(r["cc"])
        if e:
            errs.append(e)
    if errs:
        raise Err(" | ".join(errs)[:300])
    return {}


def xray_users(ib):
    o = xcfg_of(ib)
    out = []
    for r in q("""SELECT c.*, ci.vuuid, ci.client_id AS cid2 FROM client_inbound ci JOIN clients c ON c.id=ci.client_id
                  WHERE ci.inbound_id=? ORDER BY c.id""", (ib["id"],)):
        if r["vuuid"] and client_state(r) == "active":
            if is_ss(ib):
                u = {"password": r["vuuid"], "email": xray_email(r["cid2"], ib["id"])}
                if not o["ss_method"].startswith("2022-"):
                    u["method"] = o["ss_method"]
                out.append(u)
                continue
            if is_trojan(ib):
                out.append({"password": r["vuuid"], "email": xray_email(r["cid2"], ib["id"]), "level": 0})
                continue
            u = {"id": r["vuuid"], "email": xray_email(r["cid2"], ib["id"]), "level": 0}
            if o["flow"]:
                u["flow"] = o["flow"]
            out.append(u)
    return out


def xray_build(ib):
    o, pki = xcfg_of(ib), pki_of(ib)
    t, sec = o["transport"], o["security"]
    tag, aport = f"in-{ib['id']}", xray_api_port(ib)
    st = {"network": t, "security": sec}
    if t == "tcp" and o["tcp_header"] == "http":
        req = {"path": [o["path"] or "/"]}
        if o["host"]:
            req["headers"] = {"Host": _comma(o["host"])}
        st["tcpSettings"] = {"header": {"type": "http", "request": req}}
    elif t == "ws":
        st["wsSettings"] = {"path": o["path"] or "/", **({"host": o["host"]} if o["host"] else {})}
    elif t == "grpc":
        st["grpcSettings"] = {"serviceName": o["service_name"], "multiMode": bool(o["multi_mode"]),
                              **({"authority": o["authority"]} if o["authority"] else {})}
    elif t == "httpupgrade":
        st["httpupgradeSettings"] = {"path": o["path"] or "/", **({"host": o["host"]} if o["host"] else {})}
    elif t == "xhttp":
        st["xhttpSettings"] = {"path": o["path"] or "/", "mode": o["xhttp_mode"], **({"host": o["host"]} if o["host"] else {})}
    elif t == "kcp":
        st["kcpSettings"] = {"header": {"type": o["kcp_header"]}, **({"seed": o["kcp_seed"]} if o["kcp_seed"] else {})}
    if sec == "tls":
        ts = {"alpn": _comma(o["alpn"]), "minVersion": o["min_ver"], "rejectUnknownSni": bool(o["reject_sni"])}
        if o["sni"]:
            ts["serverName"] = o["sni"]
        if o["tls_mode"] == "self":
            ts["certificates"] = [{"certificate": pki["tls_crt"].strip().splitlines(), "key": pki["tls_key"].strip().splitlines()}]
        elif ib_node(ib) and o["tls_mode"] == "panel":      # روی نود فایل گواهی پنل وجود ندارد؛ محتوا داخل کانفیگ می‌رود
            ts["certificates"] = [{"certificate": (_read(setting("tls_cert")) or "").strip().splitlines(),
                                   "key": (_read(setting("tls_key")) or "").strip().splitlines()}]
        else:
            cf, kf = (setting("tls_cert"), setting("tls_key")) if o["tls_mode"] == "panel" else (o["tls_cert"], o["tls_key"])
            ts["certificates"] = [{"certificateFile": cf, "keyFile": kf}]
        st["tlsSettings"] = ts
    elif sec == "reality":
        st["realitySettings"] = {"show": False, "dest": o["reality_dest"], "xver": 0, "serverNames": _comma(o["server_names"]),
                                 "privateKey": pki.get("reality_priv", ""), "shortIds": _comma(o["short_ids"]) or [""]}
    _extend_stream(st, o, True)
    if o["extra_stream"]:
        _deep_merge(st, json.loads(o["extra_stream"]))
    settings = {"clients": xray_users(ib)} if is_trojan(ib) else {"clients": xray_users(ib), "decryption": "none"}
    if o["fallback_dest"]:
        fd = o["fallback_dest"]
        settings["fallbacks"] = [{"dest": int(fd) if fd.isdigit() else fd, "xver": o["fallback_xver"]}]
    if o["fallback_rules"]:
        settings["fallbacks"] = o["fallback_rules"] + settings.get("fallbacks", [])
    inbound = {"tag": tag, "listen": o["listen"], "port": ib["port"], "protocol": "trojan" if is_trojan(ib) else "vless", "settings": settings, "streamSettings": st}
    if is_ss(ib):
        ssst = {"method": o["ss_method"], "network": o["ss_network"], "clients": settings["clients"]}
        if o["ss_method"].startswith("2022-"):
            ssst["password"] = pki.get("ss_key", "")
        inbound = {"tag": tag, "listen": o["listen"], "port": ib["port"], "protocol": "shadowsocks", "settings": ssst}
        if st.get("sockopt"):
            inbound["streamSettings"] = {"sockopt": st["sockopt"]}
    if o["sniffing"]:
        inbound["sniffing"] = _inbound_sniffing(o)
    rules = [{"type": "field", "inboundTag": ["api"], "outboundTag": "api"}]
    if o["block_bt"]:
        rules.append({"type": "field", "protocol": ["bittorrent"], "outboundTag": "block"})
    if o["block_private"]:
        rules.append({"type": "field", "ip": PRIVATE_CIDRS, "outboundTag": "block"})
    outbounds = [{"tag": "direct", "protocol": "freedom", "settings": {"domainStrategy": o["domain_strategy"]}},
                 {"tag": "block", "protocol": "blackhole"}]
    tcc = tor_exit_of(o)
    warp = o.get("exit") == "warp"
    proxy_tag = "warp" if warp else "tor"
    if tcc or warp:
        sp = WARP_PORT if warp else tor_ports(tcc)[0]
        outbounds = [{"tag": proxy_tag, "protocol": "socks", "settings": {"address": "127.0.0.1", "port": sp}},
                     {"tag": proxy_tag+"-dns", "protocol": "dns"},
                     {"tag": "block", "protocol": "blackhole"}]
        rules += [{"type": "field", "inboundTag": [tag], "network": "udp", "port": "53", "outboundTag": proxy_tag+"-dns"},
                  {"type": "field", "inboundTag": [tag], "network": "udp", "outboundTag": "block"},
                  {"type": "field", "inboundTag": [tag], "outboundTag": proxy_tag}]
    cfg_ = {"log": {"loglevel": "warning"}, "stats": {},
            "api": {"tag": "api", "services": ["StatsService", "HandlerService", "RoutingService"]},
            "policy": {"levels": {"0": {"statsUserUplink": True, "statsUserDownlink": True, "statsUserOnline": True}}},
            "inbounds": [{"tag": "api", "listen": "127.0.0.1", "port": aport, "protocol": "dokodemo-door",
                          "settings": {"address": "127.0.0.1"}}, inbound],
            "outbounds": outbounds,
            "routing": {"domainStrategy": "AsIs", "rules": rules}}
    if tcc or warp:
        cfg_["dns"] = {"servers": [TOR_DOH], "queryStrategy": "UseIPv4", "disableFallback": True}
    return cfg_


XP = ("vless", "shadowsocks", "trojan")


def _ukey(u):
    return (u.get("id") or u.get("password"), u.get("email"))


def xray_adu_payload(cfg, users):
    """JSON برای «xray api adu» (افزودن زندهٔ کاربر بدون ری‌استارت)"""
    ib_ = cfg["inbounds"][1]
    if ib_["protocol"] == "shadowsocks":
        st = {k: v for k, v in ib_["settings"].items() if k != "clients"}
    elif ib_["protocol"] == "trojan":
        st = {}
    else:
        st = {"decryption": "none"}
    return {"inbounds": [{"tag": ib_["tag"], "protocol": ib_["protocol"], "port": ib_["port"], "listen": ib_["listen"],
                          "settings": {**st, "clients": users}}]}


def xray_summary(ib):
    cfg = xray_build(ib)
    for i in cfg["inbounds"]:
        if i.get("protocol") == "shadowsocks":
            if i["settings"].get("password"):
                i["settings"]["password"] = "********"
            for u in i["settings"]["clients"]:
                u["password"] = u["password"][:4] + "-****"
        if i.get("protocol") in ("vless", "trojan"):
            st = i["streamSettings"]
            if "realitySettings" in st:
                st["realitySettings"]["privateKey"] = "********"
            for c_ in st.get("tlsSettings", {}).get("certificates", []):
                if "key" in c_:
                    c_["key"] = ["********"]
            for u in i["settings"]["clients"]:
                if "id" in u:
                    u["id"] = u["id"][:8] + "-****"
                else:
                    u["password"] = u["password"][:4] + "-****"
    return json.dumps(cfg, indent=2, ensure_ascii=False)


def xray_shape(cfg):
    """کانفیگ بدون لیست کاربران؛ برای تشخیص اینکه فقط کاربرها عوض شده‌اند"""
    c = json.loads(json.dumps(cfg))
    for i in c.get("inbounds", []):
        if i.get("protocol") in XP:
            i["settings"]["clients"] = []
    return c


def xray_fw(ib, add):
    for net in xray_nets(ib):
        r = ["INPUT", "-p", net, "--dport", str(ib["port"]), "-j", "ACCEPT"]
        exists = run(["iptables", "-C"] + r, timeout=8)[0] == 0
        if add and not exists:
            run(["iptables", "-I"] + r, timeout=8)
        elif not add and exists:
            run(["iptables", "-D"] + r, timeout=8)


def _check_local_xray(cfg, path):
    """Keep the exact document accepted by the installed binary, including older SOCKS formats."""
    def validate():
        write_file(path, json.dumps(cfg, indent=2, ensure_ascii=False), 0o600, backup=False)
        return run([xray_bin(), "run", "-test", "-c", path], timeout=30)

    for ob in cfg.get("outbounds", ()):
        if ob.get("tag") in ("tor","warp") and ob.get("protocol") == "socks":
            settings = ob["settings"]
            ob["settings"] = {"servers": [settings]}
            result = validate()
            if result[0] == 0:
                return result
            ob["settings"] = settings
            break
    return validate()


def apply_vless(ib, restart=False):
    if ib_node(ib):
        return apply_vless_remote(ib, restart)
    name = ib["name"]
    if not ib["enabled"]:
        return teardown(ib) or ""
    e = ensure_xray()
    if e:
        return f"{name}: {e}"
    tcc = tor_exit_of(xcfg_of(ib))
    if tcc:
        e = tor_ensure(tcc)
        if e:
            return f"{name}: {e}"
    try:
        cfg = xray_build(ib)
    except Exception as ex:
        return f"{name}: کانفیگ Xray ساخته نشد — {ex}"
    path = xray_path(ib)
    old = None
    try:
        old = json.loads(_read(path) or "")
    except Exception:
        old = None
    os.makedirs(XRAY_DIR, exist_ok=True)
    # The service may be restarted at any time. Only publish a validated file.
    with tempfile.TemporaryDirectory(dir=XRAY_DIR) as stage:
        tmp_cfg = os.path.join(stage, "check.json")
        rc, o_, e_ = _check_local_xray(cfg, tmp_cfg)
        if rc != 0:
            return f"{name}: کانفیگ Xray معتبر نیست — {(e_ or o_).strip()[-300:]}"
        os.replace(tmp_cfg, path)
    ensure_xray_unit()
    if ib["auto_rules"]:
        xray_fw(ib, True)
    unit = xray_unit(ib)
    up = xray_up(ib)
    need = restart or not up or old is None or xray_shape(old) != xray_shape(cfg)
    if not need:
        old_ids = {_ukey(u) for i in old["inbounds"] if i.get("protocol") in XP for u in i["settings"]["clients"]}
        new = [u for u in cfg["inbounds"][1]["settings"]["clients"]]
        new_ids = {_ukey(u) for u in new}
        if old_ids - new_ids:
            need = True          # حذف کاربر → ری‌استارت تا اتصال‌های بازِ او قطع شود
        elif new_ids - old_ids:
            tmp = path + ".add.json"
            add = xray_adu_payload(cfg, [u for u in new if _ukey(u) not in old_ids])
            write_file(tmp, json.dumps(add), 0o600, backup=False)
            rc, _, _ = run([xray_bin(), "api", "adu", f"-s=127.0.0.1:{cfg['inbounds'][0]['port']}", tmp], timeout=15)
            try:
                os.remove(tmp)
            except OSError:
                pass
            need = rc != 0
    if need:
        run(["systemctl", "enable", unit], timeout=15)
        rc, _, err = run(["systemctl", "restart", unit], timeout=40)
        if rc != 0:
            return f"{name}: راه‌اندازی Xray ناموفق بود — {err.strip()[-250:]} (journalctl -u {unit} -e)"
        time.sleep(0.8)
        if not xray_up(ib):
            return f"{name}: Xray بعد از اجرا متوقف شد (پورت {ib['port']} اشغال است؟) — journalctl -u {unit} -e"
    return ""


def vless_teardown(ib):
    if ib_node(ib):
        return vless_teardown_remote(ib)
    try:
        xray_fw(ib, False)
    except Exception:
        pass
    if run(["systemctl", "disable", "--now", xray_unit(ib)], timeout=30)[0] and iface_up(ib):
        return "توقف سرویس تأیید نشد"
    try:
        os.remove(xray_path(ib))
    except OSError:
        pass


def _account_traffic(cid, up, down):
    """Charge the same delta to the client, owner and issuing API key."""
    if (not up and not down) or min(up, down) < 0 or up + down >= 2**63:
        return
    with transaction():
        _charge_traffic(cid,up,down)


def _charge_traffic(cid,up,down):
    """Caller holds the write transaction, including any per-session counters."""
    x("UPDATE clients SET up_bytes=up_bytes+?, down_bytes=down_bytes+? WHERE id=?", (up, down, cid))
    x("UPDATE admins SET used_bytes=used_bytes+? WHERE id=(SELECT owner_id FROM clients WHERE id=?)",
      (up + down, cid))
    x("UPDATE api_keys SET used_bytes=used_bytes+? WHERE id=(SELECT key_id FROM clients WHERE id=?)",
      (up + down, cid))


def _vless_ingest(ib, out):
    """خروجی «xray api statsquery» یک اینباند را به مصرف کلاینت‌ها اضافه می‌کند (هم لوکال، هم نود)"""
    try:
        stats = json.loads(out).get("stat") or []
    except Exception:
        return
    if not isinstance(stats, list):
        return
    per = {}
    for item in stats:
        if not isinstance(item, dict):
            continue
        m = re.fullmatch(r"user>>>([0-9]{1,19})-([0-9]{1,19})@sp>>>traffic>>>(uplink|downlink)", str(item.get("name", "")))
        value = str(item.get("value", ""))
        if not m or int(m[2]) != ib["id"] or not re.fullmatch("[0-9]{1,19}", value):
            continue
        cid = int(m[1])
        if 0 < cid < 2**63:
            per.setdefault(cid, [0, 0])[0 if m[3] == "uplink" else 1] += int(value)
    for cid, (up, down) in per.items():
        if 0 < up + down < 2**63:
            _account_traffic(cid, up, down)
            x("UPDATE clients SET last_seen=? WHERE id=?", (now(), cid))
            x("UPDATE client_inbound SET last_hs=? WHERE client_id=? AND inbound_id=?", (now(), cid, ib["id"]))


def collect_vless_stats():
    for ib in q("SELECT * FROM inbounds WHERE enabled=1 AND proto IN ('vless','ss','trojan') AND COALESCE(node_id,0)=0"):
        if not xray_bin() or not xray_up(ib):
            continue
        try:
            cfg = json.loads(_read(xray_path(ib)) or "")
            aport = cfg["inbounds"][0]["port"]
        except Exception:
            continue
        rc, out, _ = run([xray_bin(), "api", "statsquery", f"-s=127.0.0.1:{aport}", "-pattern", "user>>>", "-reset=true"], timeout=15)
        if rc != 0:
            continue
        _vless_ingest(ib, out)


def ss_link(c, ci, ib):
    """ss://  — 2022: method:serverKey:userKey به‌صورت percent-encoded (SIP022)؛ AEAD قدیمی: base64url(method:password) (SIP002)"""
    o = xcfg_of(ib)
    m, host = o["ss_method"], ep_host(ib)
    if ":" in host and not host.startswith("["):
        host = f"[{host}]"
    if m.startswith("2022-"):
        ui = quote(m, safe="") + ":" + quote(pki_of(ib).get("ss_key", "") + ":" + ci["vuuid"], safe="")
    else:
        ui = base64.urlsafe_b64encode(f"{m}:{ci['vuuid']}".encode()).decode().rstrip("=")
    return f"ss://{ui}@{host}:{ib['endpoint_port'] or ib['port']}#" + quote(link_remark(c, ci, ib))


def arvan_domain(raw):
    name = str(raw).strip().lower().rstrip(".")
    if len(name) > 253 or not re.fullmatch(r"(?:[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?\.)+[a-z]{2,63}", name):
        raise Err("نام دامنه معتبر نیست؛ فقط نام کامل بدون پورت و https وارد کنید")
    return name


def arvan_hosts(raw):
    names = list(dict.fromkeys(arvan_domain(v) for v in re.split(r"[\s,،]+", raw) if v))
    if len(names) > 8:
        raise Err("حداکثر ۸ دامنه برای هر اینباند مجاز است")
    return names


def arvan_alpn(t):
    return "http/1.1" if t in ("ws", "httpupgrade") else "h2" if t == "grpc" else "h2,http/1.1"


def arvan_client(ib, domain=None):
    if ib["proto"] not in ("vless", "trojan") or (isinstance(ib, dict) and ib.get("_arvan_domain")):
        return ib
    o = xcfg_of(ib)
    if not o["arvan_hosts"]:
        return ib
    host = domain or o["arvan_hosts"].split(",")[0]
    o["sni"] = host
    o["authority" if o["transport"] == "grpc" else "host"] = host
    return dict(ib, endpoint=host, endpoint_port=443, xcfg=json.dumps(o), _arvan_domain=host)



def vless_link(c, ci, ib):
    ib = arvan_client(ib)
    if is_ss(ib):
        return ss_link(c, ci, ib)
    o = xcfg_of(ib)
    t, sec = o["transport"], o["security"]
    host = ep_host(ib)
    if ":" in host and not host.startswith("["):
        host = f"[{host}]"
    trj = is_trojan(ib)
    P = ([] if trj else [("encryption", "none")]) + [("type", t)]
    if t == "tcp" and o["tcp_header"] == "http":
        P += [("headerType", "http"), ("path", quote(o["path"] or "/", safe="")), ("host", quote(o["host"], safe=""))]
    elif t in ("ws", "httpupgrade", "xhttp"):
        P.append(("path", quote(o["path"] or "/", safe="")))
        if o["host"]:
            P.append(("host", quote(o["host"], safe="")))
        if t == "xhttp":
            P.append(("mode", o["xhttp_mode"]))
            extra = _transport_options(o, False)
            if extra:
                P.append(("extra", quote(json.dumps(extra, separators=(",", ":")), safe="")))
    elif t == "grpc":
        P += [("serviceName", quote(o["service_name"], safe="")), ("mode", "multi" if o["multi_mode"] else "gun")]
        if o["authority"]:
            P.append(("authority", quote(o["authority"], safe="")))
    elif t == "kcp":
        P.append(("headerType", o["kcp_header"]))
        if o["kcp_seed"]:
            P.append(("seed", quote(o["kcp_seed"], safe="")))
    P.append(("security", sec))
    if sec != "none" and o["flow"]:
        P.append(("flow", o["flow"]))
    if sec == "tls":
        P.append(("sni", o["sni"] or host.strip("[]")))
        if o["fp"]:
            P.append(("fp", o["fp"]))
        if o["alpn"]:
            P.append(("alpn", quote(o["alpn"], safe="")))
        if o["tls_mode"] == "self" and pki_of(ib).get("tls_pcs"):
            P.append(("pcs", pki_of(ib)["tls_pcs"]))      # pinnedPeerCertSha256 (Xray جدید)
        elif o["allow_insecure"]:
            P.append(("allowInsecure", "1"))
    elif sec == "reality":
        P += [("sni", _comma(o["server_names"])[0]), ("fp", o["fp"] or "chrome"), ("pbk", o["reality_pub"]),
              ("sid", (_comma(o["short_ids"]) or [""])[0])]
        if o["spider_x"] and o["spider_x"] != "/":
            P.append(("spx", quote(o["spider_x"], safe="")))
    if o["packet_encoding"]:
        P.append(("packetEncoding", o["packet_encoding"]))
    scheme, ident = ("trojan", quote(ci["vuuid"], safe="")) if trj else ("vless", ci["vuuid"])
    return (f"{scheme}://{ident}@{host}:{ib['endpoint_port'] or ib['port']}?" + "&".join(f"{k}={v}" for k, v in P)
            + "#" + quote(link_remark(c, ci, ib)))


def is_custom_sub(ib):
    return is_vless(ib) and bool(xcfg_of(ib).get("custom_sub"))


def vless_client_config(c, ci, ib, modern=False):
    """کانفیگ کامل Xray (مثل «Custom config» در v2rayNG) برای یک کلاینت"""
    ib = arvan_client(ib)
    o = xcfg_of(ib)
    t, sec = o["transport"], o["security"]
    host = ep_host(ib).strip("[]")
    user = {"id": ci["vuuid"], "encryption": "none", "level": 0}
    if sec != "none" and o["flow"]:
        user["flow"] = o["flow"]
    ss = {"network": t, "security": sec}
    if t == "tcp" and o["tcp_header"] == "http":
        ss["tcpSettings"] = {"header": {"type": "http", "request": {"path": [o["path"] or "/"],
                                                                      "headers": {"Host": [h for h in _comma(o["host"])]}}}}
    elif t == "ws":
        ss["wsSettings"] = {"path": o["path"] or "/", "host": o["host"]}
    elif t == "httpupgrade":
        ss["httpupgradeSettings"] = {"path": o["path"] or "/", "host": o["host"]}
    elif t == "xhttp":
        ss["xhttpSettings"] = {"path": o["path"] or "/", "host": o["host"], "mode": o["xhttp_mode"]}
    elif t == "grpc":
        ss["grpcSettings"] = {"serviceName": o["service_name"], "multiMode": bool(o["multi_mode"]),
                              **({"authority": o["authority"]} if o["authority"] else {})}
    elif t == "kcp":
        ss["kcpSettings"] = {"header": {"type": o["kcp_header"]}, **({"seed": o["kcp_seed"]} if o["kcp_seed"] else {})}
    if sec == "tls":
        tl = {"serverName": o["sni"] or host, "allowInsecure": bool(o["allow_insecure"])}
        if o["fp"]:
            tl["fingerprint"] = o["fp"]
        if o["alpn"]:
            tl["alpn"] = _comma(o["alpn"])
        if o["tls_mode"] == "self" and pki_of(ib).get("tls_pcs"):
            tl.pop("allowInsecure", None)  # Also covers records saved by older versions.
            tl["pinnedPeerCertSha256"] = pki_of(ib)["tls_pcs"]
        ss["tlsSettings"] = tl
    elif sec == "reality":
        ss["realitySettings"] = {"serverName": _comma(o["server_names"])[0], "fingerprint": o["fp"] or "chrome",
                                 "publicKey": o["reality_pub"], "shortId": (_comma(o["short_ids"]) or [""])[0],
                                 "spiderX": o["spider_x"] or "/"}
    _extend_stream(ss, o, False)
    sniff = {"enabled": True, "destOverride": ["http", "tls", "quic", "fakedns"], "routeOnly": False}
    cfg = {
        "remarks": link_remark(c, ci, ib),
        "log": {"access": "", "error": "", "loglevel": "warning"},
        "inbounds": [
            {"tag": "socks", "port": 10808, "listen": "127.0.0.1", "protocol": "socks", "sniffing": sniff,
             "settings": {"auth": "noauth", "udp": True, "allowTransparent": False}},
            {"tag": "http", "port": 10809, "listen": "127.0.0.1", "protocol": "http", "sniffing": sniff,
             "settings": {"allowTransparent": False}}],
        "outbounds": [
            {"tag": "proxy", "protocol": "vless",
             "settings": {"vnext": [{"address": host, "port": int(ib["endpoint_port"] or ib["port"]), "users": [user]}]},
             "streamSettings": ss, "mux": {"enabled": False, "concurrency": -1}},
            {"tag": "direct", "protocol": "freedom", "settings": {}},
            {"tag": "block", "protocol": "blackhole", "settings": {"response": {"type": "http"}}}],
        "dns": {"servers": ["1.1.1.1", "8.8.8.8"]},
        "routing": {"domainStrategy": "AsIs", "rules": [{"type": "field", "network": "tcp,udp", "outboundTag": "proxy"}]}}
    if is_ss(ib):
        m = o["ss_method"]
        pw = (pki_of(ib).get("ss_key", "") + ":" + ci["vuuid"]) if m.startswith("2022-") else ci["vuuid"]
        cfg["outbounds"][0] = {"tag": "proxy", "protocol": "shadowsocks",
                               "settings": {"servers": [{"address": host, "port": int(ib["endpoint_port"] or ib["port"]),
                                                         "method": m, "password": pw, "level": 0}]}}
    if is_trojan(ib):
        cfg["outbounds"][0] = {"tag": "proxy", "protocol": "trojan",
                               "settings": {"servers": [{"address": host, "port": int(ib["endpoint_port"] or ib["port"]),
                                                         "password": ci["vuuid"], "level": 0}]},
                               "streamSettings": ss, "mux": {"enabled": False, "concurrency": -1}}
    if modern:
        # New Xray rejects the old nested outbound format. Keep /custom stable for older apps.
        proxy = cfg["outbounds"][0]
        proxy.pop("mux", None)
        settings = proxy["settings"]
        if "vnext" in settings:
            node = settings["vnext"][0]
            proxy["settings"] = dict(node["users"][0], address=node["address"], port=node["port"])
        else:
            proxy["settings"] = settings["servers"][0]
        if sec == "tls":
            ss["tlsSettings"].pop("allowInsecure", None)
    return cfg


# ------------------------------ OpenVPN (سرویس openvpn-server@<name>) ------------------------------
def ovpn_conf_path(ib):
    return f"{OVPN_DIR}/{ib['name']}.conf"


def ovpn_ccd(ib):
    return f"{OVPN_DIR}/{ib['name']}-ccd"


def ovpn_unit(ib):
    return f"openvpn-server@{ib['name']}"


def ovpn_up(ib):
    return run(["systemctl", "is-active", "--quiet", ovpn_unit(ib)], timeout=8)[0] == 0


def ensure_ovpn_pkgs():
    if shutil.which("openvpn") and shutil.which("openssl"):
        return ""
    if not shutil.which("apt-get"):
        return "openvpn نصب نیست؛ دستی نصب کنید"
    env = ["env", "DEBIAN_FRONTEND=noninteractive", "apt-get"]
    run(env + ["update", "-y"], timeout=180)
    rc, _, err = run(env + ["install", "-y", "openvpn", "openssl"], timeout=600)
    if rc != 0 or not shutil.which("openvpn"):
        return "نصب openvpn ناموفق بود: " + err.strip()[-250:]
    return ""


def ovpn_cipher_lines(o):
    c = o["cipher"]
    lst = ":".join([c] + [x_ for x_ in ("AES-256-GCM", "AES-128-GCM", "CHACHA20-POLY1305") if x_ != c])
    if o["legacy"]:
        return [f"ncp-ciphers {lst}", f"cipher {c}"]
    return [f"data-ciphers {lst}", f"data-ciphers-fallback {c}"]


def ovpn_server_conf(ib, mask=False):
    o, pki = ovpn_of(ib), pki_of(ib)
    net = ipaddress.ip_interface(ib["address4"]).network
    hid = "********\n"
    L = [f"# SepiPanel — {ib['name']}", f"port {ib['port']}", f"proto {o['transport']}", f"dev {ib['name']}", "dev-type tun",
         f"server {net.network_address} {net.netmask}", "topology subnet", "keepalive 10 120", "persist-key", "persist-tun",
         "dh none", "tls-version-min 1.2", "auth SHA256", "verb 3", "remote-cert-tls client"] + ovpn_cipher_lines(o)
    if o["transport"] == "udp":
        L.append("explicit-exit-notify 1")
    if ib["mtu"]:
        L += [f"tun-mtu {ib['mtu']}", f"mssfix {max(536, ib['mtu'] - 40)}"]
    L += [f"client-config-dir {ovpn_ccd(ib)}", "ccd-exclusive", f"status {OVPN_RUN}/status-{ib['name']}.log 5", "status-version 2",
          f"management {OVPN_RUN}/{ib['name']}.sock unix"]
    if o["redirect"]:
        L.append('push "redirect-gateway def1"')
    for dn in [d_ for d_ in re.split(r"[,\s]+", ib["dns"] or "") if re.fullmatch(r"\d+\.\d+\.\d+\.\d+", d_)]:
        L.append(f'push "dhcp-option DNS {dn}"')
    for r_ in filter(None, o["routes"].split(", ")):
        n = ipaddress.ip_network(r_, strict=False)
        if n.version == 4:
            L.append(f'push "route {n.network_address} {n.netmask}"')
    if o["extra_server"]:
        L.append(o["extra_server"])
    L += ["<ca>", pki["ca_crt"].strip(), "</ca>", "<cert>", pki["srv_crt"].strip(), "</cert>",
          "<key>", (hid.strip() if mask else pki["srv_key"].strip()), "</key>"]
    if o["tlscrypt"]:
        L += ["<tls-crypt>", (hid.strip() if mask else pki["tc"].strip()), "</tls-crypt>"]
    return "\n".join(L) + "\n"


def ovpn_client_conf(c, ci, ib):
    o, pki = ovpn_of(ib), pki_of(ib)
    host = ep_host(ib).strip("[]")
    L = [f"# {oneline(c['name'])} @ {ib['name']}", "client", "dev tun", f"proto {o['transport']}",
         f"remote {host} {ib['endpoint_port'] or ib['port']}", "resolv-retry infinite", "nobind", "persist-key", "persist-tun",
         "remote-cert-tls server", "auth SHA256", "tls-version-min 1.2", "verb 3"] + ovpn_cipher_lines(o)
    if ib["mtu"]:
        L += [f"tun-mtu {ib['mtu']}", f"mssfix {max(536, ib['mtu'] - 40)}"]
    if o["extra_client"]:
        L.append(o["extra_client"])
    L += ["<ca>", pki["ca_crt"].strip(), "</ca>", "<cert>", (ci["ovpn_crt"] or "").strip(), "</cert>",
          "<key>", (ci["ovpn_key"] or "").strip(), "</key>"]
    if o["tlscrypt"]:
        L += ["<tls-crypt>", pki["tc"].strip(), "</tls-crypt>"]
    return "\n".join(L) + "\n"


def ovpn_fw(ib, add):
    o = ovpn_of(ib)
    out = ib["nat_iface"] or detect_iface()
    net = ipaddress.ip_interface(ib["address4"]).network
    rules = [("filter", ["FORWARD", "-i", ib["name"], "-j", "ACCEPT"]), ("filter", ["FORWARD", "-o", ib["name"], "-j", "ACCEPT"]),
             ("nat", ["POSTROUTING", "-s", str(net), "-o", out, "-j", "MASQUERADE"]),
             ("filter", ["INPUT", "-p", o["transport"], "--dport", str(ib["port"]), "-j", "ACCEPT"])]
    if add:
        run(["sysctl", "-w", "net.ipv4.ip_forward=1"], timeout=8)
    for tbl, r in rules:
        exists = run(["iptables", "-t", tbl, "-C"] + r, timeout=8)[0] == 0
        if add and not exists:
            run(["iptables", "-t", tbl, "-A" if tbl == "nat" else "-I"] + r, timeout=8)
        elif not add and exists:
            run(["iptables", "-t", tbl, "-D"] + r, timeout=8)


def ovpn_mgmt(ib, cmds):
    """دستورهای management (مثل kill <CN>) را روی سوکت یونیکسی سرویس می‌فرستد"""
    if not cmds:
        return
    try:
        sk = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        sk.settimeout(3)
        sk.connect(f"{OVPN_RUN}/{ib['name']}.sock")
        try:
            sk.recv(4096)
        except Exception:
            pass
        for c_ in cmds:
            sk.sendall((c_ + "\n").encode())
            time.sleep(0.05)
            try:
                sk.recv(4096)
            except Exception:
                pass
        sk.sendall(b"quit\n")
        sk.close()
    except Exception:
        pass


def ovpn_status(ib):
    """{CN: (real_addr, bytes_rx, bytes_tx)}؛ rx = از کلاینت (آپلود)"""
    p = f"{OVPN_RUN}/status-{ib['name']}.log"
    try:
        if time.time() - os.path.getmtime(p) > 40:
            return None
    except OSError:
        return None
    out = {}
    text = _read(p) or ""
    if not text.rstrip().endswith("END"):
        return None  # Missing or still being written, not a confirmed disconnect.
    for ln in text.splitlines():
        if ln.startswith("CLIENT_LIST,"):
            f = ln.split(",")
            if len(f) > 6:
                try:
                    out[f[1]] = (f[2], int(f[5]), int(f[6]))
                except ValueError:
                    pass
    return out


def apply_ovpn(ib, restart=False):
    name = ib["name"]
    if not ib["enabled"]:
        return teardown(ib) or ""
    e = ensure_ovpn_pkgs()
    if e:
        return f"{name}: {e}"
    try:
        conf = ovpn_server_conf(ib)
    except Exception as ex:
        return f"{name}: کانفیگ OpenVPN ساخته نشد — {ex}"
    ch = write_file(ovpn_conf_path(ib), conf, 0o600)
    ccd = ovpn_ccd(ib)
    os.makedirs(ccd, exist_ok=True)
    os.chmod(ccd, 0o755)
    want = {}
    for r in q("""SELECT c.*, ci.ovpn_cn FROM client_inbound ci JOIN clients c ON c.id=ci.client_id
                  WHERE ci.inbound_id=?""", (ib["id"],)):
        if r["ovpn_cn"]:
            want[r["ovpn_cn"]] = client_state(r) == "active"
    for cn, act in want.items():
        write_file(os.path.join(ccd, cn), "# SepiPanel\n" if act else "disable\n", 0o644, backup=False)
    gone = []
    for fn in os.listdir(ccd):
        if fn not in want:
            gone.append(fn)
            try:
                os.remove(os.path.join(ccd, fn))
            except OSError:
                pass
    if ib["auto_rules"]:
        ovpn_fw(ib, True)
    if restart or ch or not ovpn_up(ib):
        run(["systemctl", "enable", ovpn_unit(ib)], timeout=15)
        rc, _, err = run(["systemctl", "restart", ovpn_unit(ib)], timeout=40)
        if rc != 0:
            return f"{name}: راه‌اندازی OpenVPN ناموفق بود — {err.strip()[-250:]} (journalctl -u {ovpn_unit(ib)} -e)"
    ovpn_mgmt(ib, ["kill " + cn for cn, act in want.items() if not act] + ["kill " + cn for cn in gone])
    return ""


def ovpn_teardown(ib):
    try:
        ovpn_fw(ib, False)
    except Exception:
        pass
    if run(["systemctl", "disable", "--now", ovpn_unit(ib)], timeout=30)[0] and iface_up(ib):
        return "توقف سرویس تأیید نشد"
    for p in (ovpn_conf_path(ib), f"{OVPN_RUN}/status-{ib['name']}.log"):
        try:
            os.remove(p)
        except OSError:
            pass
    shutil.rmtree(ovpn_ccd(ib), ignore_errors=True)


def collect_ovpn_stats():
    for ib in q("SELECT * FROM inbounds WHERE enabled=1 AND proto='ovpn'"):
        cur = ovpn_status(ib)
        if cur is None:
            continue
        for r in q("SELECT * FROM client_inbound WHERE inbound_id=? AND ovpn_cn!=''", (ib["id"],)):
            s_ = cur.get(r["ovpn_cn"])
            if not s_:
                if r["last_rx"] or r["last_tx"]:
                    x("UPDATE client_inbound SET last_rx=0, last_tx=0 WHERE client_id=? AND inbound_id=?", (r["client_id"], ib["id"]))
                continue
            real, rx, tx = s_
            drx = rx - r["last_rx"] if rx >= r["last_rx"] else rx
            dtx = tx - r["last_tx"] if tx >= r["last_tx"] else tx
            x("UPDATE client_inbound SET last_rx=?, last_tx=?, last_hs=?, endpoint=? WHERE client_id=? AND inbound_id=?",
              (rx, tx, now(), real, r["client_id"], ib["id"]))
            x("UPDATE clients SET last_seen=? WHERE id=?", (now(), r["client_id"]))
            _account_traffic(r["client_id"], drx, dtx)


# ------------------------------ L2TP/IPsec (xl2tpd + strongSwan) ------------------------------
PPP_RUN = "/run/sepipanel-ppp"
BLK_B, BLK_E = "# BEGIN SEPIPANEL", "# END SEPIPANEL"
L2TP_FILES = dict(xl2tpd="/etc/xl2tpd/xl2tpd.conf", ppp="/etc/ppp/options.xl2tpd", chap="/etc/ppp/chap-secrets",
                  ipsec_conf="/etc/ipsec.conf", ipsec_secrets="/etc/ipsec.secrets",
                  up="/etc/ppp/ip-up.d/sepipanel", down="/etc/ppp/ip-down.d/sepipanel")


def _read(path):
    try:
        with open(path, encoding="utf-8") as f:
            return f.read()
    except OSError:
        return None


def write_file(path, content, mode=0o600, backup=True):
    """فقط در صورت تغییر می‌نویسد؛ True = تغییر کرد. نسخه اصلی فایل یک‌بار با پسوند .orig نگه داشته می‌شود."""
    old = _read(path)
    if old == content:
        return False
    os.makedirs(os.path.dirname(path), exist_ok=True)
    if backup and old is not None and BLK_B not in old and "SepiPanel" not in old and not os.path.exists(path + ".orig"):
        try:
            shutil.copy2(path, path + ".orig")
        except OSError:
            pass
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        f.write(content)
    os.chmod(path, mode)
    return True


def write_block(path, body, mode=0o600, head=""):
    """بلوک مخصوص پنل را داخل فایل مشترک (chap-secrets, ipsec.conf, ...) می‌نویسد/حذف می‌کند و بقیه را دست‌نخورده می‌گذارد."""
    old = _read(path)
    if old is None and not body:
        return False
    base = re.sub(re.escape(BLK_B) + r".*?" + re.escape(BLK_E) + r"\n?", "", old if old is not None else head, flags=re.S)
    new = base
    if body:
        new = base.rstrip("\n") + ("\n" if base.strip() else "") + f"{BLK_B}\n{body.rstrip(chr(10))}\n{BLK_E}\n"
    return write_file(path, new, mode)


def ipsec_svc():
    for n in ("strongswan-starter", "strongswan", "ipsec"):
        if run(["systemctl", "cat", n + ".service"], timeout=8)[0] == 0:
            return n
    return None


def l2tp_up():
    s = ipsec_svc()
    return bool(s) and run(["systemctl", "is-active", "--quiet", "xl2tpd"], timeout=8)[0] == 0 \
        and run(["systemctl", "is-active", "--quiet", s], timeout=8)[0] == 0


def ensure_l2tp_pkgs():
    if shutil.which("xl2tpd") and shutil.which("ipsec"):
        return ""
    if not shutil.which("apt-get"):
        return "xl2tpd و strongswan نصب نیستند؛ دستی نصب کنید"
    env = ["env", "DEBIAN_FRONTEND=noninteractive", "apt-get"]
    run(env + ["update", "-y"], timeout=180)
    rc, _, err = run(env + ["install", "-y", "xl2tpd", "strongswan"], timeout=600)
    run(env + ["install", "-y", "strongswan-starter"], timeout=300)   # در بعضی نسخه‌ها جداست؛ خطایش مهم نیست
    if rc != 0 or not (shutil.which("xl2tpd") and shutil.which("ipsec")):
        return "نصب xl2tpd/strongswan ناموفق بود: " + err.strip()[-250:]
    return ""


def l2tp_pool(ib):
    net = ipaddress.ip_interface(ib["address4"])
    lo, hi, gw = int(net.network.network_address) + 1, int(net.network.broadcast_address) - 1, int(net.ip)
    if lo <= gw <= hi:
        if gw - lo > hi - gw:
            hi = gw - 1
        else:
            lo = gw + 1
    if lo > hi:
        raise Err("ساب‌نت L2TP برای رنج آی‌پی کوچک است")
    return str(ipaddress.ip_address(lo)), str(ipaddress.ip_address(hi)), str(net.ip)


def l2tp_fw(ib, add):
    out = ib["nat_iface"] or detect_iface()
    net = ipaddress.ip_interface(ib["address4"]).network
    rules = [("filter", ["FORWARD", "-i", "ppp+", "-j", "ACCEPT"]), ("filter", ["FORWARD", "-o", "ppp+", "-j", "ACCEPT"]),
             ("nat", ["POSTROUTING", "-s", str(net), "-o", out, "-j", "MASQUERADE"]),
             ("filter", ["INPUT", "-p", "udp", "-m", "multiport", "--dports", "500,4500", "-j", "ACCEPT"]),
             ("filter", ["INPUT", "-p", "esp", "-j", "ACCEPT"])]
    if add:
        run(["sysctl", "-w", "net.ipv4.ip_forward=1"], timeout=8)
    for tbl, r in rules:
        exists = run(["iptables", "-t", tbl, "-C"] + r, timeout=8)[0] == 0
        if add and not exists:
            run(["iptables", "-t", tbl, "-A" if tbl == "nat" else "-I"] + r, timeout=8)
        elif not add and exists:
            run(["iptables", "-t", tbl, "-D"] + r, timeout=8)


def ppp_sessions():
    """{username: ppp_iface} برای اتصال‌های زنده (فایل‌ها را اسکریپت ip-up می‌سازد)"""
    out = {}
    try:
        names = os.listdir(PPP_RUN)
    except OSError:
        return out
    live = {ln.split(":")[0].strip() for ln in _read("/proc/net/dev").splitlines()[2:]} if _read("/proc/net/dev") else set()
    for n in names:
        if n not in live:
            try:
                os.remove(os.path.join(PPP_RUN, n))
            except OSError:
                pass
            continue
        u = (_read(os.path.join(PPP_RUN, n)) or "").strip()
        if u:
            out[u] = n
    return out


def ppp_kick(iface):
    try:
        pid = int((_read(f"/var/run/{iface}.pid") or "0").split()[0])
        if pid > 1:
            os.kill(pid, 15)
    except Exception:
        pass


def l2tp_summary(ib):
    lo, hi, gw = l2tp_pool(ib)
    return (f"# L2TP/IPsec (xl2tpd + strongSwan) — {ib['name']}\nIPsec PSK = ********\nGateway = {gw}\n"
            f"Pool = {lo} - {hi}\nDNS = {ib['dns'] or '-'}\nMTU/MRU = {ib['mtu'] or 1400}\n"
            f"UDP 500, 4500 (IPsec) + 1701 (L2TP داخل IPsec)\n")


def apply_l2tp(ib, restart=False):
    name = ib["name"]
    if not ib["enabled"]:
        return teardown(ib) or ""
    e = ensure_l2tp_pkgs()
    if e:
        return f"{name}: {e}"
    try:
        lo, hi, gw = l2tp_pool(ib)
    except Err as ex:
        return f"{name}: {ex}"
    dns4 = [d for d in re.split(r"[,\s]+", ib["dns"] or "") if re.fullmatch(r"\d+\.\d+\.\d+\.\d+", d)][:2]
    mtu = ib["mtu"] or 1400
    F = L2TP_FILES
    ch = write_file(F["xl2tpd"], "; SepiPanel — auto-generated\n[global]\nport = 1701\n\n[lns default]\n"
                    f"ip range = {lo}-{hi}\nlocal ip = {gw}\nrequire chap = yes\nrefuse pap = yes\n"
                    "require authentication = yes\nname = l2tpd\npppoptfile = /etc/ppp/options.xl2tpd\nlength bit = yes\n", 0o644)
    ch |= write_file(F["ppp"], "# SepiPanel — auto-generated\nipcp-accept-local\nipcp-accept-remote\nrefuse-pap\nrefuse-eap\n"
                     + "".join(f"ms-dns {d}\n" for d in dns4)
                     + f"noccp\nauth\nhide-password\nname l2tpd\nproxyarp\nlcp-echo-interval 30\nlcp-echo-failure 4\n"
                       f"mtu {mtu}\nmru {mtu}\n", 0o644)
    write_file(F["up"], "#!/bin/sh\n# SepiPanel\nmkdir -p /run/sepipanel-ppp\nprintf '%s' \"$PEERNAME\" > \"/run/sepipanel-ppp/$PPP_IFACE\"\nexit 0\n", 0o755)
    write_file(F["down"], "#!/bin/sh\n# SepiPanel\nrm -f \"/run/sepipanel-ppp/$PPP_IFACE\"\nexit 0\n", 0o755)
    # کاربران فعال
    active, lines_ = set(), []
    for r in q("""SELECT c.*, ci.l2tp_user, ci.l2tp_pass FROM client_inbound ci
                  JOIN clients c ON c.id=ci.client_id WHERE ci.inbound_id=? ORDER BY c.id""", (ib["id"],)):
        if r["l2tp_user"] and r["l2tp_pass"] and client_state(r) == "active":
            active.add(r["l2tp_user"])
            lines_.append(f'"{r["l2tp_user"]}" l2tpd "{r["l2tp_pass"]}" *')
    write_block(F["chap"], "\n".join(lines_), 0o600)
    # IPsec
    ch_ip = write_block(F["ipsec_conf"], (
        "conn sepi-l2tp\n    type=transport\n    authby=secret\n    rekey=no\n    keyingtries=%forever\n"
        "    left=%any\n    leftprotoport=17/1701\n    right=%any\n    rightprotoport=17/%any\n    ikev2=never\n"
        "    ike=aes256-sha1-modp2048,aes128-sha1-modp2048,aes256-sha256-modp2048,aes128-sha256-modp2048,"
        "aes256-sha1-modp1024,aes128-sha1-modp1024,3des-sha1-modp1024!\n"
        "    esp=aes256-sha1,aes128-sha1,aes256-sha256,aes128-sha256,3des-sha1!\n"
        "    ikelifetime=8h\n    keylife=1h\n    dpddelay=30\n    dpdtimeout=120\n    dpdaction=clear\n    auto=add"),
        0o644, head="config setup\n    uniqueids=no\n\n")
    ch_sec = write_block(F["ipsec_secrets"], f'%any %any : PSK "{ib["psk"]}"', 0o600)
    if ib["auto_rules"]:
        l2tp_fw(ib, True)
    svc_ip = ipsec_svc()
    if not svc_ip:
        return f"{name}: سرویس strongSwan پیدا نشد (apt install strongswan strongswan-starter)"
    if restart or ch_ip or ch_sec or run(["systemctl", "is-active", "--quiet", svc_ip], timeout=8)[0] != 0:
        run(["systemctl", "enable", svc_ip], timeout=15)
        rc, _, err = run(["systemctl", "restart", svc_ip], timeout=40)
        if rc != 0:
            return f"{name}: راه‌اندازی IPsec ناموفق بود — {err.strip()[-250:]}"
    else:
        run(["ipsec", "rereadsecrets"], timeout=10)
    if restart or ch or run(["systemctl", "is-active", "--quiet", "xl2tpd"], timeout=8)[0] != 0:
        run(["systemctl", "enable", "xl2tpd"], timeout=15)
        rc, _, err = run(["systemctl", "restart", "xl2tpd"], timeout=30)
        if rc != 0:
            return f"{name}: راه‌اندازی xl2tpd ناموفق بود — {err.strip()[-250:]}"
    for u, iface in ppp_sessions().items():     # کاربرِ غیرفعال/حذف‌شده/تمام‌شده قطع شود
        if u not in active:
            ppp_kick(iface)
    return ""


def l2tp_teardown(ib):
    try:
        l2tp_fw(ib, False)
    except Exception:
        pass
    for u, iface in ppp_sessions().items():
        ppp_kick(iface)
    F = L2TP_FILES
    write_block(F["chap"], "")
    write_block(F["ipsec_secrets"], "")
    if write_block(F["ipsec_conf"], ""):
        run(["ipsec", "reload"], timeout=10)
    if run(["systemctl", "disable", "--now", "xl2tpd"], timeout=20)[0] and iface_up(ib):
        return "توقف سرویس تأیید نشد"


def collect_l2tp_stats():
    ib = q("SELECT * FROM inbounds WHERE enabled=1 AND proto='l2tp'", (), True)
    if not ib:
        return
    sess = ppp_sessions()
    ctr = {}
    for ln in (_read("/proc/net/dev") or "").splitlines()[2:]:
        nm, _, rest = ln.partition(":")
        f = rest.split()
        if len(f) >= 9:
            ctr[nm.strip()] = (int(f[0]), int(f[8]))
    for r in q("SELECT * FROM client_inbound WHERE inbound_id=? AND l2tp_user!=''", (ib["id"],)):
        iface = sess.get(r["l2tp_user"])
        if not iface or iface not in ctr:
            if r["last_rx"] or r["last_tx"]:
                x("UPDATE client_inbound SET last_rx=0, last_tx=0 WHERE client_id=? AND inbound_id=?", (r["client_id"], ib["id"]))
            continue
        rx, tx = ctr[iface]
        drx = rx - r["last_rx"] if rx >= r["last_rx"] else rx
        dtx = tx - r["last_tx"] if tx >= r["last_tx"] else tx
        x("UPDATE client_inbound SET last_rx=?, last_tx=?, last_hs=? WHERE client_id=? AND inbound_id=?",
          (rx, tx, now(), r["client_id"], ib["id"]))
        x("UPDATE clients SET last_seen=? WHERE id=?", (now(), r["client_id"]))
        _account_traffic(r["client_id"], drx, dtx)



# ------------------------------ اعمال روی سیستم ------------------------------
def iface_up(ib):
    if is_mt(ib):
        return mt_up(ib)
    if is_l2tp(ib):
        return l2tp_up()
    if is_ovpn(ib):
        return ovpn_up(ib)
    if is_vless(ib):
        return xray_up(ib)
    return run([tools(ib)[0], "show", ib["name"]])[0] == 0


def teardown(ib):
    if is_mt(ib):
        return mt_teardown(ib)
    if is_l2tp(ib):
        return l2tp_teardown(ib)
    if is_ovpn(ib):
        return ovpn_teardown(ib)
    if is_vless(ib):
        return vless_teardown(ib)
    p = conf_path(ib)
    if iface_up(ib):
        cmd = [tools(ib)[1], "down", p] if os.path.exists(p) else ["ip","link","del",ib["name"]]
        if run(cmd)[0] and iface_up(ib):
            return "توقف رابط شبکه تأیید نشد"
    run(["systemctl", "disable", svc(ib)])
    try:
        os.remove(p)
    except OSError:
        pass


def write_conf(ib):
    p = conf_path(ib)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with tempfile.TemporaryDirectory(dir=os.path.dirname(p)) as folder:
        staged = os.path.join(folder, "interface.conf")
        write_file(staged, server_conf(ib), 0o600, backup=False)
        os.replace(staged, p)
    return p


def apply_inbound(iid, restart=False):
    try:
        result = _apply_inbound(iid, restart)
        if result:
            event("inbound",iid,"sync","warn")
        return result
    except Exception:
        event("inbound",iid,"sync","error")
        raise
    finally:
        _invalidate_probe()


def _apply_inbound(iid, restart=False):
    """برمی‌گرداند: رشته‌ی خطا یا ''"""
    with APPLY_LOCK:
        ib = q("SELECT * FROM inbounds WHERE id=?", (iid,), True)
        if not ib:
            return ""
        name = ib["name"]
        if is_mt(ib):
            return apply_mt(ib,restart)
        if is_l2tp(ib):
            return apply_l2tp(ib, restart)
        if is_ovpn(ib):
            return apply_ovpn(ib, restart)
        if is_vless(ib):
            return apply_vless(ib, restart)
        wg, wgq = tools(ib)
        if not ib["enabled"]:
            return teardown(ib) or ""
        up = iface_up(ib)
        if up and restart and os.path.exists(conf_path(ib)):
            run([wgq, "down", conf_path(ib)])
            up = False
        p = write_conf(ib)
        if not up:
            rc, _, err = run([wgq, "up", p])
            if rc != 0:
                return f"{name}: بالا آمدن اینترفیس ناموفق بود — {err.strip()[-300:]}"
            run(["systemctl", "enable", svc(ib)])
            return ""
        rc, stripped, err = run([wgq, "strip", p])
        if rc != 0:
            return f"{name}: {err.strip()[-300:]}"
        tmp = p + ".sync"
        old = os.umask(0o077)
        try:
            with open(tmp, "w") as f:
                f.write(stripped)
        finally:
            os.umask(old)
        rc, _, err = run([wg, "syncconf", name, tmp])
        try:
            os.remove(tmp)
        except OSError:
            pass
        return "" if rc == 0 else f"{name}: syncconf ناموفق — {err.strip()[-300:]}"


def apply_many(ids, restart=False):
    warnings = []
    for iid in sorted(set(ids)):
        try:
            warning = apply_inbound(iid, restart)
        except Exception:
            log.exception("sync failed for inbound %s", iid)
            warning = f"تغییر ثبت شد. اینباند {iid} به همگام‌سازی نیاز دارد"
        if warning:
            warnings.append(warning)
    return " | ".join(warnings)


def sync_inbound_clients(iid):
    ib = q("SELECT * FROM inbounds WHERE id=?", (iid,), True)
    rows = q("SELECT * FROM client_inbound WHERE inbound_id=?", (iid,))
    if is_mt(ib):
        if mt_shared(ib) and rows:
            raise Err("برای اتصال کاربر، اینباند MTProto اختصاصی بسازید")
        for r in rows:
            if not r["vuuid"]:
                x("UPDATE client_inbound SET vuuid=? WHERE client_id=? AND inbound_id=?",
                  (secrets.token_hex(16),r["client_id"],iid))
        return ""
    srv4 = "" if is_vless(ib) else str(ipaddress.ip_interface(ib["address4"]).ip)
    if is_l2tp(ib):
        for r in rows:
            if not r["l2tp_user"] or not r["l2tp_pass"]:
                u = r["l2tp_user"]
                while not u or q("SELECT 1 FROM client_inbound WHERE l2tp_user=?", (u,), True):
                    u = "u" + secrets.token_hex(4)
                x("UPDATE client_inbound SET l2tp_user=?, l2tp_pass=?, ip4='', ip6='', psk='' WHERE client_id=? AND inbound_id=?",
                  (u, r["l2tp_pass"] or rand_secret(12), r["client_id"], iid))
        return srv4
    if is_vless(ib):
        for r in rows:
            if not r["vuuid"]:
                x("UPDATE client_inbound SET vuuid=?, ip4='', ip6='', psk='' WHERE client_id=? AND inbound_id=?",
                  (ss_rand_key(xcfg_of(ib)["ss_method"]) if is_ss(ib) else secrets.token_urlsafe(18) if is_trojan(ib) else str(uuid.uuid4()),
                   r["client_id"], iid))
        return srv4
    if is_ovpn(ib):
        pki, kt = pki_of(ib), ovpn_of(ib)["keytype"]
        for r in rows:
            if not (r["ovpn_cn"] and r["ovpn_crt"] and r["ovpn_key"]):
                cn = "c" + secrets.token_hex(6)
                crt, key = ovpn_sign(pki, cn, False, kt)
                x("UPDATE client_inbound SET ovpn_cn=?, ovpn_crt=?, ovpn_key=?, ip4='', ip6='', psk='' WHERE client_id=? AND inbound_id=?",
                  (cn, crt, key, r["client_id"], iid))
        return srv4
    if ib["address6"]:
        a6 = ipaddress.ip_interface(ib["address6"])
        free6 = _free_addresses(a6.network,{r["ip6"] for r in rows if r["ip6"]},str(a6.ip))
    for r in rows:
        ip6, psk = r["ip6"], r["psk"]
        if ib["address6"]:
            if not ip6:
                ip6 = next(free6)
        else:
            ip6 = ""
        if ib["use_psk"] and not psk:
            psk = gen_psk()
        elif not ib["use_psk"]:
            psk = ""
        if (ip6, psk) != (r["ip6"], r["psk"]):
            x("UPDATE client_inbound SET ip6=?, psk=? WHERE client_id=? AND inbound_id=?",
              (ip6, psk, r["client_id"], iid))
    return srv4


# ------------------------------ کلاینت‌ها ------------------------------
def norm_link(L):
    return dict(
        allowed_ips=check_cidrs(L.get("allowed_ips"), "AllowedIPs"),
        keepalive=num(L.get("keepalive"), -1, -1, 65535, "Keepalive"),
        dns=check_dns(L.get("dns")), mtu=num(L.get("mtu"), 0, 0, 9200, "MTU"),
        extra_allowed=check_cidrs(L.get("extra_allowed"), "Extra AllowedIPs"))


def add_or_update_link(cid, ib, L, sync=True):
    if mt_shared(ib):
        raise Err("پروکسی عمومی به کلاینت وصل نمی‌شود. حالت اختصاصی را انتخاب کنید")
    if is_mt(ib) or is_l2tp(ib) or is_ovpn(ib) or is_vless(ib):      # L2TP/OpenVPN/VLESS: تنظیم جدا ندارد؛ فقط یوزر/گواهی/UUID ساخته می‌شود
        if not q("SELECT 1 FROM client_inbound WHERE client_id=? AND inbound_id=?", (cid, ib["id"]), True):
            x("INSERT INTO client_inbound(client_id,inbound_id,ip4,keepalive) VALUES(?,?,'',-1)", (cid, ib["id"]))
        if sync:
            sync_inbound_clients(ib["id"])
        return
    n = norm_link(L)
    cur = q("SELECT * FROM client_inbound WHERE client_id=? AND inbound_id=?", (cid, ib["id"]), True)
    a4 = ipaddress.ip_interface(ib["address4"])
    used4 = {r["ip4"] for r in q("SELECT ip4 FROM client_inbound WHERE inbound_id=? AND client_id!=?", (ib["id"], cid))}
    want = str(L.get("ip4") or "").strip()
    if want:
        try:
            ip = ipaddress.ip_address(want)
            assert ip in a4.network.hosts() if a4.network.num_addresses <= 65536 else ip in a4.network
        except Exception:
            raise Err(f"IP «{want}» در ساب‌نت {ib['name']} معتبر نیست")
        if want == str(a4.ip) or want in used4:
            raise Err(f"IP «{want}» قبلاً استفاده شده")
        ip4 = want
    else:
        ip4 = cur["ip4"] if cur else alloc(a4.network, used4, str(a4.ip))
    if cur:
        x("""UPDATE client_inbound SET ip4=?, allowed_ips=?, keepalive=?, dns=?, mtu=?, extra_allowed=?
             WHERE client_id=? AND inbound_id=?""",
          (ip4, n["allowed_ips"], n["keepalive"], n["dns"], n["mtu"], n["extra_allowed"], cid, ib["id"]))
    else:
        x("""INSERT INTO client_inbound(client_id,inbound_id,ip4,allowed_ips,keepalive,dns,mtu,extra_allowed)
             VALUES(?,?,?,?,?,?,?,?)""",
          (cid, ib["id"], ip4, n["allowed_ips"], n["keepalive"], n["dns"], n["mtu"], n["extra_allowed"]))
    if sync:
        sync_inbound_clients(ib["id"])


def parse_client_basic(d):
    name = oneline(d.get("name"))[:64]
    if not name:
        raise Err("نام کلاینت لازم است")
    limit = _gb_bytes(d.get("limit_gb"))
    rp = str(d.get("reset_period") or "")
    if rp not in ("", "daily", "weekly", "monthly"):
        raise Err("بازه ریست ترافیک نامعتبر است")
    return dict(name=name, note=str(d.get("note") or "")[:500], limit_bytes=limit,
                expiry=num(d.get("expiry"), 0, 0, 253402300799, "تاریخ انقضا"), reset_period=rp,
                max_users=num(d.get("max_users"), 0, 0, 1000, "تعداد کاربر همزمان"))


def _checked_links(data):
    links = data.get("links", [])
    if not isinstance(links, list) or any(not isinstance(link, dict) for link in links):
        raise Err("اتصال‌ها باید فهرستی از تنظیمات اینباندها باشند")
    return links


def _issue_cert(ib):
    kt = ovpn_of(ib)["keytype"]
    cn = "c" + secrets.token_hex(6)
    crt, key = ovpn_sign(pki_of(ib), cn, False, kt)
    return (ib["pki"], kt, cn, crt, key)


def _stage_certs(links, count, cid=None):
    result = {}
    for link in links:
        iid = num(link.get("inbound_id"))
        ib = q("SELECT * FROM inbounds WHERE id=?", (iid,), True)
        if not ib:
            raise Err("اینباند انتخاب‌شده وجود ندارد")
        if not is_ovpn(ib) or iid in result:
            continue
        if cid and q("SELECT 1 FROM client_inbound WHERE client_id=? AND inbound_id=? AND ovpn_cn!=''",
                     (cid, iid), True):
            continue
        result[iid] = [_issue_cert(ib) for _ in range(count)]
    return result


def _store_cert(cid, ib, issued):
    if not issued or issued[:2] != (ib["pki"], ovpn_of(ib)["keytype"]):
        raise Err("مشخصات OpenVPN تغییر کرده، فهرست را تازه کنید و دوباره تلاش کنید")
    x("""UPDATE client_inbound SET ovpn_cn=?,ovpn_crt=?,ovpn_key=?
         WHERE client_id=? AND inbound_id=?""", (*issued[2:], cid, ib["id"]))


def save_links(cid, links, staged, sync=True):
    touched = set()
    ids = set()
    for L in links or []:
        ib = q("SELECT * FROM inbounds WHERE id=?", (num(L.get("inbound_id")),), True)
        if not ib:
            raise Err("اینباند انتخاب‌شده وجود ندارد")
        iid = ib["id"]
        if iid in ids:
            raise Err("اینباند تکراری انتخاب شده است")
        ids.add(iid)
        add_or_update_link(cid, ib, L, sync=False)
        if is_ovpn(ib):
            existing = q("SELECT ovpn_cn FROM client_inbound WHERE client_id=? AND inbound_id=?", (cid, iid), True)
            if not existing["ovpn_cn"]:
                _store_cert(cid, ib, staged[iid].pop() if staged.get(iid) else None)
        elif sync:
            sync_inbound_clients(iid)
        touched.add(iid)
    for r in q("SELECT inbound_id FROM client_inbound WHERE client_id=?", (cid,)):
        if r["inbound_id"] not in ids:
            x("DELETE FROM client_inbound WHERE client_id=? AND inbound_id=?", (cid, r["inbound_id"]))
            touched.add(r["inbound_id"])
    return touched


# ------------------------------ آمار و محدودیت‌ها ------------------------------
def collect_stats():
    changed = set()
    ibs = q("SELECT * FROM inbounds WHERE enabled=1")
    for collect in (collect_l2tp_stats, collect_ovpn_stats, collect_vless_stats, collect_mt_stats):
        try:
            collect()
        except Exception:
            log.exception("traffic source %s failed", getattr(collect, "__name__", "unknown"))
    for ib in ibs:
        if is_mt(ib) or is_l2tp(ib) or is_ovpn(ib) or is_vless(ib):
            continue
        rc, out, _ = run([tools(ib)[0], "show", ib["name"], "dump"], timeout=10)
        if rc != 0:
            continue
        for ln in out.strip().splitlines()[1:]:
            f = ln.split("\t")
            if len(f) < 8:
                continue
            try:
                pub, ep, hs, rx, tx = f[0], f[2], int(f[4] or 0), int(f[5] or 0), int(f[6] or 0)
                if min(hs, rx, tx) < 0 or max(hs, rx, tx) >= 2**63:
                    continue
            except ValueError:
                continue
            r = q("""SELECT ci.*, c.id AS cid FROM client_inbound ci JOIN clients c ON c.id=ci.client_id
                     WHERE ci.inbound_id=? AND c.public_key=?""", (ib["id"], pub), True)
            if not r:
                continue
            drx = rx - r["last_rx"] if rx >= r["last_rx"] else rx
            dtx = tx - r["last_tx"] if tx >= r["last_tx"] else tx
            x("UPDATE client_inbound SET last_rx=?, last_tx=?, last_hs=?, endpoint=? WHERE client_id=? AND inbound_id=?",
              (rx, tx, hs or r["last_hs"], "" if ep == "(none)" else ep, r["cid"], ib["id"]))
            _account_traffic(r["cid"], drx, dtx)

            if hs:
                x("UPDATE clients SET last_seen=MAX(last_seen,?) WHERE id=?", (hs, r["cid"]))
    for c in q("SELECT * FROM clients WHERE reset_period!=''"):
        span = {"daily": 86400, "weekly": 7 * 86400, "monthly": 30 * 86400}.get(c["reset_period"])
        if span and now() - (c["last_reset"] or c["created"] or 0) >= span:
            x("UPDATE clients SET up_bytes=0, down_bytes=0, last_reset=? WHERE id=?", (now(), c["id"]))
            if not c["enabled"] and c["reason"] == "limit":
                x("UPDATE clients SET enabled=1, reason='' WHERE id=?", (c["id"],))
                changed |= {r["inbound_id"] for r in q("SELECT inbound_id FROM client_inbound WHERE client_id=?", (c["id"],))}
    for c in q("SELECT * FROM clients WHERE enabled=1"):
        st = usage_state(c)
        if st != "active":
            x("UPDATE clients SET enabled=0, reason=? WHERE id=?", (st, c["id"]))
            changed |= {r["inbound_id"] for r in q("SELECT inbound_id FROM client_inbound WHERE client_id=?", (c["id"],))}
    for a in q("SELECT * FROM admins"):       # ادمینی که حجم/زمانش تمام شد یا تمدید شد → کلاینت‌هایش قطع/وصل شود
        st = admin_state(a)
        if ADM_STATE.get(a["id"], st) != st:
            changed |= admin_inbounds(a["id"])
        ADM_STATE[a["id"]] = st
    for k in q("SELECT * FROM api_keys"):     # کلیدی که حجم/زمانش تمام شد یا تمدید شد → کلاینت‌های ساخته‌شده با آن قطع/وصل شود
        st = key_quota_state(k)
        if KEY_STATE.get(k["id"], st) != st:
            changed |= key_inbounds(k["id"])
        KEY_STATE[k["id"]] = st
    if changed:
        w = apply_many(changed)
        if w:
            log.warning(w)


# ------------------------------ محدودیت کاربر همزمان (همهٔ پروتکل‌ها) ------------------------------
# VLESS: آی‌پی‌های آنلاین از Xray (روی همین سرور و روی نودها) → آی‌پی اضافه با rule مسیریابی فقط برای همان کاربر بلاک می‌شود
# WireGuard/AmneziaWG: پیِر با دو آی‌پی که مدام جابه‌جا می‌شود = اشتراک‌گذاری؛ آی‌پی اضافه با iptables روی پورت UDP بلاک می‌شود
# L2TP: نشست‌های PPP هم‌نام؛ نشست‌های اضافه (جدیدترین‌ها) قطع می‌شوند
# OpenVPN: هر حساب یک گواهی دارد و سرور (بدون duplicate-cn) همیشه فقط یک نشست برای هر حساب نگه می‌دارد
LIM_SECS = 60          # مدت بلاک آی‌پی اضافه (تا وقتی هنوز تلاش می‌کند تمدید می‌شود)
LIM_INTERVAL = 5
LIM_TAG = "sepi-lim"
LIM = {"allowed": {}, "blocked": {}, "wg": {}, "wgb": {}}   # allowed[cid]=[ip]  blocked[(cid,ip)]={until,ibs}
NODE_ONLINE = {}       # id اینباندِ نود → (زمان، users) از آخرین probe


def limit_plan(max_users, allowed, current):
    """آی‌پی‌هایی که از قبل آنلاین‌اند جا را نگه می‌دارند؛ بقیه فقط اگر جا باشد پذیرفته می‌شوند"""
    allowed = [ip for ip in allowed if ip in current]
    excess = []
    for ip in sorted(current):
        if ip in allowed:
            continue
        if len(allowed) < max_users:
            allowed.append(ip)
        else:
            excess.append(ip)
    return allowed, excess


def wg_observe(st, ip, t):
    """st: وضعیت یک کلاینت وایرگارد؛ هر بار آی‌پیِ endpoint فعلی را ثبت می‌کند"""
    st["seen"] = {k: v for k, v in st.get("seen", {}).items() if v[1] > t - 60}
    st["seen"].setdefault(ip, [t, t])[1] = t
    if st.get("last") and st["last"] != ip:
        st.setdefault("flips", []).append(t)
    st["last"] = ip
    st["flips"] = [f for f in st.get("flips", []) if f > t - 60]


def wg_excess(st, mx):
    """جابه‌جایی‌های پشت‌سرهم (حداقل ۲ بار در ۶۰ ثانیه) = چند دستگاه هم‌زمان؛ قدیمی‌ترین آی‌پی‌ها می‌مانند"""
    if len(st.get("flips", [])) < 2:
        return []
    ips = sorted(st["seen"], key=lambda i: st["seen"][i][0])
    return ips[mx:]


def _xray_aport(ib):
    try:
        return json.loads(_read(xray_path(ib)) or "")["inbounds"][0]["port"]
    except Exception:
        return None


def _rule_json(ib, cid, ip):
    return json.dumps({"routing": {"rules": [{"ruleTag": f"lim-{cid}-{ip}", "type": "field",
                                              "user": [xray_email(cid, ib["id"])], "source": [ip], "outboundTag": "block"}]}})


def _node_xray(ib, args, rule=None):
    n = q("SELECT * FROM nodes WHERE id=?", (ib_node(ib),), True)
    if not n:
        return False
    xb, path = shlex.quote(n["xray_bin"] or XRAY_BIN), shlex.quote(xray_path(ib))
    sc = (f"P=$(grep -m1 -o '\"port\": *[0-9]*' {path} 2>/dev/null | grep -o '[0-9]*$'); [ -n \"$P\" ] || exit 1; ")
    if rule is not None:
        sc += f"T=$(mktemp); printf '%s' {shlex.quote(rule)} > \"$T\"; {xb} api {args} -s=127.0.0.1:$P \"$T\"; R=$?; rm -f \"$T\"; exit $R"
    else:
        sc += f"{xb} api {args} -s=127.0.0.1:$P"
    try:
        return node_call(n, lambda s: s.run(sc, timeout=30))[0] == 0
    except Exception as e:
        log.warning("limit node: %s", e)
        return False


def xray_block_ip(ib, cid, ip):
    if ib_node(ib):
        return _node_xray(ib, "adrules -append", _rule_json(ib, cid, ip))
    ap = _xray_aport(ib)
    if not ap:
        return False
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        f.write(_rule_json(ib, cid, ip))
        tmp = f.name
    try:
        return run([xray_bin(), "api", "adrules", f"-s=127.0.0.1:{ap}", "-append", tmp], timeout=10)[0] == 0
    finally:
        try:
            os.remove(tmp)
        except OSError:
            pass


def xray_unblock_ip(ib, cid, ip):
    if ib_node(ib):
        _node_xray(ib, f"rmrules {shlex.quote(f'lim-{cid}-{ip}')}")
        return
    ap = _xray_aport(ib)
    if ap:
        run([xray_bin(), "api", "rmrules", f"-s=127.0.0.1:{ap}", f"lim-{cid}-{ip}"], timeout=10)


def _ipt(ip, port, add):
    """DROP یودی‌پی‌ی آی‌پی روی پورت وایرگارد (فقط INPUT همین سرور)"""
    exe = "ip6tables" if ":" in ip else "iptables"
    r = ["INPUT", "-s", ip, "-p", "udp", "--dport", str(port), "-m", "comment", "--comment", LIM_TAG, "-j", "DROP"]
    exists = run([exe, "-C"] + r, timeout=8)[0] == 0
    if add and not exists:
        return run([exe, "-I"] + r, timeout=8)[0] == 0
    if not add and exists:
        run([exe, "-D"] + r, timeout=8)
    return True


def lim_cleanup_rules():
    """بعد از ری‌استارت پنل، بلاک‌های قبلی پاک شوند"""
    for exe in ("iptables", "ip6tables"):
        rc, out, _ = run([exe, "-S", "INPUT"], timeout=8)
        if rc != 0:
            continue
        for ln in out.splitlines():
            if LIM_TAG in ln and ln.startswith("-A "):
                run([exe, "-D"] + shlex.split(ln[3:]), timeout=8)


def _online_from(users, ib, limited, online):
    for u in users or []:
        m = re.fullmatch(r"(\d+)-(\d+)@sp", u.get("email", ""))
        if not m or int(m.group(2)) != ib["id"] or int(m.group(1)) not in limited:
            continue
        for e in u.get("ips") or []:
            if e.get("ip"):
                online.setdefault(int(m.group(1)), {}).setdefault(e["ip"], set()).add(ib["id"])


def _enforce_vless(limited, t):
    ibs, online = {}, {}
    for ib in q("SELECT * FROM inbounds WHERE enabled=1 AND proto IN ('vless','ss','trojan')"):
        if ib_node(ib):
            c = NODE_ONLINE.get(ib["id"])
            if not c or t - c[0] > 45 or not xray_up(ib):
                continue
            ibs[ib["id"]] = ib
            _online_from(c[1], ib, limited, online)
            continue
        if not xray_bin() or not xray_up(ib):
            continue
        ap = _xray_aport(ib)
        if not ap:
            continue
        ibs[ib["id"]] = ib
        rc, out, _ = run([xray_bin(), "api", "statsonlineiplist", f"-s=127.0.0.1:{ap}", "-all"], timeout=8)
        if rc != 0:
            continue
        try:
            _online_from(json.loads(out or "{}").get("users"), ib, limited, online)
        except Exception:
            continue
    for cid, mx in limited.items():
        cur = online.get(cid, {})
        allowed, excess = limit_plan(mx, LIM["allowed"].get(cid, []), set(cur))
        LIM["allowed"][cid] = allowed
        linked = {r["inbound_id"] for r in q("SELECT inbound_id FROM client_inbound WHERE client_id=?", (cid,))}
        for ip in excess:
            rec = LIM["blocked"].get((cid, ip))
            if not rec:
                rec = LIM["blocked"][(cid, ip)] = {"ibs": set(), "until": 0}
                log.info("limit: client %s over %s users — blocking %s", cid, mx, ip)
            for iid in linked & set(ibs):
                if iid not in rec["ibs"] and xray_block_ip(ibs[iid], cid, ip):
                    rec["ibs"].add(iid)
            rec["until"] = t + LIM_SECS
    for key in list(LIM["blocked"]):
        cid, ip = key
        rec = LIM["blocked"][key]
        if (cid not in limited or ip in LIM["allowed"].get(cid, []) or rec["until"] < t
                or len(LIM["allowed"].get(cid, [])) < limited[cid]):      # جای خالی شد → بلاک برداشته شود
            for iid in rec["ibs"]:
                if iid in ibs:
                    xray_unblock_ip(ibs[iid], cid, ip)
            del LIM["blocked"][key]
    for cid in [c for c in LIM["allowed"] if c not in limited]:
        del LIM["allowed"][cid]


def _enforce_wg(limited, t):
    pubs = {r["public_key"]: r["id"] for r in q("SELECT id, public_key FROM clients WHERE max_users>0 AND enabled=1")}
    ibs = [ib for ib in q("SELECT * FROM inbounds WHERE enabled=1 AND proto='wg'")] if pubs or LIM["wgb"] else []
    seen_on = {}                                   # (cid, ip) -> {(iid, port)}
    eps_by_ib = {}
    for ib in ibs:
        rc, out, _ = run([tools(ib)[0], "show", ib["name"], "dump"], timeout=8)
        if rc != 0:
            continue
        eps = {}
        for ln in out.strip().splitlines()[1:]:
            f = ln.split("\t")
            if len(f) < 8 or f[2] in ("", "(none)"):
                continue
            ip = f[2].rpartition(":")[0].strip("[]")
            eps[f[0]] = ip
            cid = pubs.get(f[0])
            if cid and int(f[4] or 0) and t - int(f[4]) < 200:
                wg_observe(LIM["wg"].setdefault(cid, {}), ip, t)
                seen_on.setdefault((cid, ip), set()).add((ib["id"], ib["port"]))
        eps_by_ib[ib["id"]] = eps
    for cid, mx in limited.items():
        st = LIM["wg"].get(cid)
        if not st:
            continue
        for ip in wg_excess(st, mx):
            rec = LIM["wgb"].get((cid, ip))
            if not rec:
                rec = LIM["wgb"][(cid, ip)] = {"rules": set(), "until": 0}
            for iid, port in seen_on.get((cid, ip), set()):
                if (iid, port) in rec["rules"]:
                    continue
                mine = {k for k, v in pubs.items() if v == cid}
                if any(e == ip and k not in mine for k, e in eps_by_ib.get(iid, {}).items()):
                    continue                         # آی‌پی با کلاینت دیگری (پشت یک NAT) مشترک است → بلاک نشود تا بی‌گناه قطع نشود
                if _ipt(ip, port, True):
                    rec["rules"].add((iid, port))
                    log.info("limit: wg client %s over %s devices — blocking %s", cid, mx, ip)
            rec["until"] = t + LIM_SECS
    for key in list(LIM["wgb"]):
        cid, ip = key
        rec = LIM["wgb"][key]
        if cid not in limited or rec["until"] < t:
            for iid, port in rec["rules"]:
                _ipt(ip, port, False)
            del LIM["wgb"][key]
            LIM["wg"].pop(cid, None)
    for cid in [c for c in LIM["wg"] if c not in limited]:
        del LIM["wg"][cid]


def ppp_all_sessions():
    """{username: [(زمان ساخت، iface)]}؛ برخلاف ppp_sessions همهٔ نشست‌های هم‌نام را نگه می‌دارد"""
    out = {}
    live = {ln.split(":")[0].strip() for ln in (_read("/proc/net/dev") or "").splitlines()[2:]}
    try:
        names = os.listdir(PPP_RUN)
    except OSError:
        return out
    for nm in names:
        if nm not in live:
            continue
        u = (_read(os.path.join(PPP_RUN, nm)) or "").strip()
        if u:
            try:
                out.setdefault(u, []).append((os.path.getmtime(os.path.join(PPP_RUN, nm)), nm))
            except OSError:
                pass
    return out


def _enforce_l2tp(limited, t):
    if not any(is_l2tp(i) for i in q("SELECT * FROM inbounds WHERE enabled=1 AND proto='l2tp'")):
        return
    sess = ppp_all_sessions()
    for r in q("SELECT client_id, l2tp_user FROM client_inbound WHERE l2tp_user!=''"):
        mx = limited.get(r["client_id"])
        ss = sorted(sess.get(r["l2tp_user"], []))
        if mx and len(ss) > mx:
            for _, iface in ss[mx:]:             # قدیمی‌ترین‌ها می‌مانند، جدیدترین‌ها قطع می‌شوند
                log.info("limit: l2tp client %s over %s sessions — kicking %s", r["client_id"], mx, iface)
                ppp_kick(iface)


def enforce_limits():
    limited = {r["id"]: r["max_users"] for r in q("SELECT id, max_users FROM clients WHERE max_users>0 AND enabled=1")}
    if not limited and not LIM["blocked"] and not LIM["wgb"]:
        return
    t = time.time()
    for fn in (_enforce_vless, _enforce_wg, _enforce_l2tp):
        try:
            fn(limited, t)
        except Exception:
            log.exception("limits %s", fn.__name__)


def limit_loop():
    try:
        lim_cleanup_rules()
    except Exception:
        log.exception("limits cleanup")
    while True:
        try:
            enforce_limits()
        except Exception:
            log.exception("limits")
        time.sleep(LIM_INTERVAL)


def stats_loop():
    while True:
        try:
            collect_stats()
        except Exception:
            log.exception("stats")
        time.sleep(STATS_INTERVAL)


def reconcile():
    # A database restore can remove an inbound while its old unit is still enabled.
    folder = os.path.join(MT_DIR,"config")
    if os.path.isdir(folder):
        with APPLY_LOCK:
            for filename in os.listdir(folder):
                if not re.fullmatch(r"[1-9][0-9]{0,17}\.py",filename):
                    continue
                iid = int(filename[:-3])
                if not q("SELECT id FROM inbounds WHERE id=? AND proto='mtproto'",(iid,),True):
                    if run(["systemctl","disable","--now",mt_unit({"id":iid})],timeout=32)[0]:
                        event("inbound",iid,"sync","error",True)
                    else:
                        try:
                            os.unlink(os.path.join(folder,filename))
                        except OSError:
                            event("inbound",iid,"sync","warn")
    for ib in q("SELECT id FROM inbounds WHERE COALESCE(node_id,0)=0"):
        try:
            w = apply_inbound(ib["id"])
            if w:
                log.warning(w)
        except Exception:
            log.exception("startup failed for inbound %s", ib["id"])


# ------------------------------ Flask ------------------------------
app = Flask(__name__)
try:
    app.json.ensure_ascii = False
except Exception:
    pass
_sk = setting("secret_key")
if not _sk:
    _sk = secrets.token_hex(32); set_setting("secret_key", _sk)
app.secret_key = _sk
app.config.update(SESSION_COOKIE_HTTPONLY=True, SESSION_COOKIE_SAMESITE="Strict", PERMANENT_SESSION_LIFETIME=7 * 86400)
FAILS = {}
WEB_LIMIT = 128
TLS_TIMEOUT = 8
WEB_LOCK = threading.Lock()
WEB = dict(active=0, peak=0, rejected=0, tls_timeouts=0, tls_errors=0,
           sub_ok=0, sub_errors=0, node_skips=0)


def web_count(key):
    with WEB_LOCK:
        WEB[key] += 1


def health_snapshot():
    with WEB_LOCK:
        data = dict(WEB)
    with _NODE_G:
        data["node_checks"] = len(_NODE_CHECKS)
    data.update(limit=WEB_LIMIT, tls=RUN["tls"], version=PANEL_VERSION)
    try:
        data["open_files"] = len(os.listdir("/proc/self/fd"))
    except OSError:
        data["open_files"] = None
    return data


def base_url():
    u = PUBLIC_URL or setting("public_url")
    if u:
        return u.rstrip("/")
    c = panel_cfg()
    if c["domain"]:
        tls = bool(tls_files())
        d = f"{'https' if tls else 'http'}://{c['domain']}"
        if (tls and c["port"] != 443) or (not tls and c["port"] != 80):
            d += f":{c['port']}"
        return d
    return request.host_url.rstrip("/")


def _who():
    """(role, admin_id) یا None. نشست‌های قدیمی بدون role همان مدیر اصلی‌اند."""
    if not session.get("u"):
        return None
    if session.get("role", "super") == "super":
        return ("super", 0) if session.get("v") == setting("sess_ver", "0") else None
    a = q("SELECT * FROM admins WHERE id=?", (session.get("aid"),), True)
    if not a or not a["enabled"] or not a["ver"] or session.get("av") != a["ver"]:
        return None
    return ("admin", a["id"])


KEYFAILS = {}
_FAIL_LOCK = threading.Lock()


def _prune_attempts():
    cutoff = now() - 300
    with _FAIL_LOCK:
        for counts in (FAILS, KEYFAILS):
            for ip, (_, stamp) in list(counts.items()):
                if stamp < cutoff:
                    counts.pop(ip, None)


def _key_who(key):
    """کلید API → (role, admin_id)؛ نامعتبر = None؛ تلاش‌های بیش‌ازحد = 'rate'"""
    ip = request.remote_addr or "?"
    n, t = KEYFAILS.get(ip, (0, now()))
    if now() - t > 300:
        n, t = 0, now()
    if n >= 30:
        return "rate"
    r = q("SELECT * FROM api_keys WHERE key_hash=? AND enabled=1", (hashlib.sha256(key.encode()).hexdigest(),), True)
    who = None
    if r:
        if r["admin_id"]:
            a = q("SELECT * FROM admins WHERE id=?", (r["admin_id"],), True)
            if a and a["enabled"]:
                who = ("admin", a["id"], r["id"])
        else:
            who = ("super", 0, r["id"])
    if not who:
        with _FAIL_LOCK:
            KEYFAILS[ip] = (n + 1, t)
        return None
    if now() - (r["last_used"] or 0) > 60:
        x("UPDATE api_keys SET last_used=? WHERE id=?", (now(), r["id"]))
    return who


def _guard(super_only, allow_key=True):
    def deco(fn):
        @wraps(fn)
        def w(*a, **k):
            h = request.headers.get("Authorization", "")
            key = h[7:].strip() if h[:7].lower() == "bearer " else request.headers.get("X-API-Key", "").strip()
            if key:                      # درخواست با کلید API (بدون کوکی؛ CSRF موضوعیت ندارد) — فقط مسیرهای auth_any
                kw = _key_who(key)
                if kw == "rate":
                    return jsonify(error="تلاش‌های زیاد؛ چند دقیقه بعد دوباره امتحان کنید"), 429
                if not kw:
                    return jsonify(error="کلید API نامعتبر یا غیرفعال است"), 401
                if super_only or not allow_key:
                    return jsonify(error="این مسیر با کلید API در دسترس نیست"), 403
                g.role, g.aid, g.key_id, g.via_key = kw[0], kw[1], kw[2], True
                return fn(*a, **k)
            who = _who()
            if not who:
                return jsonify(error="auth"), 401
            if super_only and who[0] != "super":
                return jsonify(error="دسترسی ندارید"), 403
            if request.method != "GET" and request.headers.get("X-Requested-With") != "sepipanel":
                return jsonify(error="bad request"), 400
            g.role, g.aid = who
            return fn(*a, **k)
        return w
    return deco


auth = _guard(True)        # فقط مدیر اصلی (پیش‌فرض همه‌ی مسیرها)
auth_any = _guard(False)   # مدیر اصلی یا ادمین (فقط مسیرهای کلاینت)
auth_adm = _guard(False, False)   # مدیر اصلی یا ادمین، فقط با نشست پنل (نه با کلید API)


@app.errorhandler(Err)
def on_err(e):
    return jsonify(error=str(e)), 400


@app.errorhandler(Exception)
def on_exc(e):
    from werkzeug.exceptions import HTTPException
    if isinstance(e, HTTPException):
        if request.path.startswith("/api/v1/"):
            return jsonify(error={404: "پیدا نشد (یا مال حساب شما نیست)", 405: "متد نامعتبر"}.get(e.code, e.name)), e.code
        return e
    log.exception("unhandled")
    event("panel",0,"internal","error")
    return jsonify(error="خطای داخلی پنل، گزارش سرویس را بررسی کنید"), 500


def body():
    data = request.get_json(silent=True)
    if data is None and not request.get_data():
        return {}
    if not isinstance(data, dict):
        raise Err("بدنهٔ درخواست باید یک شیء JSON معتبر باشد")
    return data


def ser_inbound(r, ups):
    d = {k: r[k] for k in r.keys() if k not in ("private_key", "pki")}
    if is_mt(r):
        d["mt"] = mt_of(r)
    d["ovpn"] = ovpn_of(r) if is_ovpn(r) else {}
    d["xcfg"] = xcfg_of(r) if is_vless(r) else {}
    d["net"] = "+".join(xray_nets(r)) if is_vless(r) else ""
    d["obf"] = obf_of(r); d["awg"] = is_awg(r); d["obf_enabled"] = 1 if is_awg(r) else 0
    d["up"] = bool(r["enabled"] and r["name"] in ups)
    d["clients"] = q("SELECT COUNT(*) n FROM client_inbound WHERE inbound_id=?", (r["id"],), True)["n"]
    return d


def serialize_clients(rows):
    """Fetch links in batches. Reuse the same inbound snapshot within this response."""
    if not rows:
        return []
    inbounds = {ib["id"]: ib for ib in q("SELECT * FROM inbounds")}
    links = collections.defaultdict(list)
    ids = [row["id"] for row in rows]
    for start in range(0, len(ids), 500):
        part = ids[start:start+500]
        for r in q("SELECT ci.*, ib.name AS ib_name, ib.proto AS ib_proto FROM client_inbound ci "
                   "JOIN inbounds ib ON ib.id=ci.inbound_id WHERE ci.client_id IN (" +
                   ",".join("?" * len(part)) + ") ORDER BY ci.client_id,ci.inbound_id", tuple(part)):
            if r["inbound_id"] in inbounds:
                links[r["client_id"]].append(r)
    base = base_url()
    g.list_remark = setting("sub_remark", SUB_REMARK_DEFAULT)
    try:
        names=dict(q("SELECT id,name FROM client_groups"))
        return [ser_client(c, links[c["id"]], inbounds, base, names) for c in rows]
    finally:
        del g.list_remark


def ser_client(c, links=None, inbounds=None, base=None, group_names=None):
    if links is None:
        links = q("""SELECT ci.*, ib.name AS ib_name, ib.proto AS ib_proto FROM client_inbound ci JOIN inbounds ib ON ib.id=ci.inbound_id
                     WHERE ci.client_id=? ORDER BY ib.id""", (c["id"],))
    d = {k: c[k] for k in ("id", "name", "token", "enabled", "reason", "public_key", "limit_bytes", "up_bytes",
                           "down_bytes", "expiry", "note", "created", "last_seen", "reset_period", "owner_id", "ext_id", "max_users")}
    d["group_id"]=c["group_id"]
    if group_names is None and c["group_id"] is not None:
        group_names=dict(q("SELECT id,name FROM client_groups WHERE id=?",(c["group_id"],)))
    d["group_name"]=(group_names or {}).get(c["group_id"])
    d["state"] = client_state(c)
    if inbounds is None:
        inbounds = {r["inbound_id"]: q("SELECT * FROM inbounds WHERE id=?", (r["inbound_id"],), True) for r in links}
    d["sub_url"] = f"{base or base_url()}/sub/{c['token']}"
    d["custom_sub_url"] = d["custom_sub_flat_url"] = ""
    for l_ in links:
        ib = inbounds.get(l_["inbound_id"])
        if ib and ib["enabled"] and not ib["exclude_sub"] and l_["vuuid"] and is_custom_sub(ib):
            d["custom_sub_url"] = d["sub_url"] + "/custom"
            d["custom_sub_flat_url"] = d["custom_sub_url"] + "?format=flat"
            break
    d["online"] = d["state"] == "active" and any(
        l["last_hs"] and 0 <= now() - l["last_hs"] < 180 and inbounds.get(l["inbound_id"])
        and inbounds[l["inbound_id"]]["enabled"] for l in links)
    d["links"] = [dict(inbound_id=l["inbound_id"], ib_name=l["ib_name"], ip4=l["ip4"], ip6=l["ip6"],
                       allowed_ips=l["allowed_ips"], keepalive=l["keepalive"], dns=l["dns"], mtu=l["mtu"],
                       extra_allowed=l["extra_allowed"], last_hs=l["last_hs"], endpoint=l["endpoint"],
                       proto=l["ib_proto"] or "wg", l2tp_user=l["l2tp_user"], l2tp_pass=l["l2tp_pass"],
                       vuuid=l["vuuid"]) for l in links]
    for L_ in d["links"]:
        if L_["proto"]=="mtproto":
            ib = inbounds.get(L_["inbound_id"])
            secret = L_.pop("vuuid","")
            if ib and ib["enabled"] and d["state"]=="active":
                try:
                    L_["mt"] = mt_links(ib, secret)
                except (Err,ValueError,TypeError):
                    pass
        if L_["proto"] in ("vless", "ss", "trojan") and L_["vuuid"]:
            try:
                L_["vlink"] = vless_link(c, L_, inbounds[L_["inbound_id"]])
            except Exception:
                L_["vlink"] = ""
    return d


# ------------------------------ امنیت و تنظیمات پنل ------------------------------
RUN = {"port": PANEL_PORT, "tls": False, "cert_mtime": 0}


def hash_pw(p, salt=None, it=240000):
    salt = salt or secrets.token_hex(16)
    return f"pbkdf2${it}${salt}${hashlib.pbkdf2_hmac('sha256', p.encode(), salt.encode(), it).hex()}"


def check_pw(p, stored):
    try:
        _, it, salt, h = stored.split("$")
        return hmac.compare_digest(hashlib.pbkdf2_hmac("sha256", p.encode(), salt.encode(), int(it)).hex(), h)
    except Exception:
        return False


def admin_user():
    return setting("admin_user") or ADMIN_USER


def check_login(u, p):
    h = setting("admin_hash")
    ok_p = check_pw(p, h) if h else hmac.compare_digest(p.encode(), ADMIN_PASS.encode())
    return hmac.compare_digest(u.encode(), admin_user().encode()) & ok_p


def panel_cfg():
    return dict(port=num(setting("panel_port"), PANEL_PORT, 1, 65535), domain=setting("panel_domain"),
                path=setting("panel_path"), cert=setting("tls_cert"), key=setting("tls_key"),
                allowed_ips=setting("allowed_ips"))


def tls_files():
    c, k = setting("tls_cert"), setting("tls_key")
    return (c, k) if c and k and os.path.isfile(c) and os.path.isfile(k) else None


UPD = {"latest": "", "url": "", "checked": 0, "err": "", "source": ""}
PANEL_STARTED = time.time()


def _ver_t(v):
    return tuple(int(n) for n in re.findall(r"\d+", str(v))[:4]) or (0,)


def repo_source():
    try:
        with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".repo")) as f:
            fields = f.read().split()
        if fields and re.fullmatch(r"[\w.-]+/[\w.-]+", fields[0]):
            branch = fields[1] if len(fields) > 1 and re.fullmatch(r"[\w./-]+", fields[1]) else "main"
            return fields[0], branch
    except OSError:
        pass
    return DEFAULT_REPO, "main"


def repo_name():
    return repo_source()[0]


def check_update():
    """Prefer the installer's branch. Older repositories may only publish releases."""
    repo, branch = repo_source()
    try:
        source = f"https://raw.githubusercontent.com/{repo}/{branch}/VERSION"
        with urllib.request.urlopen(source, timeout=10) as r:
            version = r.read(64).decode("ascii").strip()
        if re.fullmatch(r"[0-9]+(?:\.[0-9]+){2}", version):
            UPD.update(latest=version, url=f"https://github.com/{repo}/tree/{branch}",
                       err="", source="branch", checked=now())
            return
    except Exception:
        pass
    hdr = {"User-Agent": "sepipanel", "Accept": "application/vnd.github+json"}
    try:
        try:
            with urllib.request.urlopen(urllib.request.Request(f"https://api.github.com/repos/{repo}/releases/latest", headers=hdr), timeout=10) as r:
                j = json.loads(r.read().decode())
            tag, url = j.get("tag_name", ""), j.get("html_url", "")
        except Exception:
            with urllib.request.urlopen(urllib.request.Request(f"https://api.github.com/repos/{repo}/tags?per_page=1", headers=hdr), timeout=10) as r:
                j = json.loads(r.read().decode())
            tag = j[0]["name"] if j else ""
            url = f"https://github.com/{repo}/releases"
        version = str(tag).lstrip("vV")
        if not re.fullmatch(r"[0-9]+(?:\.[0-9]+){2}", version):
            raise ValueError("No stable version")
        if not isinstance(url, str) or not url.startswith(f"https://github.com/{repo}/"):
            url = f"https://github.com/{repo}/releases"
        UPD.update(latest=version, url=url, err="", source="release", checked=now())
    except Exception:
        UPD.update(latest="", url="", checked=now(), source="",
                   err="بررسی نسخه از گیت‌هاب ناموفق بود. اتصال سرور را بررسی و دوباره تلاش کنید.")


def update_loop():
    time.sleep(20)
    while True:
        try:
            check_update()
        except Exception:
            log.exception("update-check")
        time.sleep(1800)


def update_info():
    info = UPD.copy()
    latest = info["latest"]
    info.update(current=PANEL_VERSION, repo=repo_name(),
                available=bool(latest) and _ver_t(latest) > _ver_t(PANEL_VERSION))
    return info


def panel_info():
    c = panel_cfg()
    tls = bool(tls_files())
    c.update(tls_on=tls, run_port=RUN["port"], user=admin_user(), default_pass=not setting("admin_hash"),
             restart_needed=(c["port"] != RUN["port"] or tls != RUN["tls"]), certbot=bool(shutil.which("certbot")),
             started=int(PANEL_STARTED), upd=update_info(), backup=backup_config())
    return c


def panel_url():
    c = panel_cfg(); tls = bool(tls_files())
    host = c["domain"] or (urlsplit("//" + request.host).hostname or "localhost")
    if ":" in host:
        host = f"[{host}]"
    d = f"{'https' if tls else 'http'}://{host}"
    if (tls and c["port"] != 443) or (not tls and c["port"] != 80):
        d += f":{c['port']}"
    return d + "/" + (c["path"] + "/" if c["path"] else "")


def port_free(port):
    s_ = socket.socket()
    try:
        s_.bind((PANEL_HOST, port))
        return True
    except OSError:
        return False
    finally:
        s_.close()


def restart_later(delay=1.2):
    def go():
        time.sleep(delay)
        os.execv(sys.executable, [sys.executable] + sys.argv)
    threading.Thread(target=go, daemon=True).start()


_WEB_SERVER = None


def _tls_stamp(files):
    return tuple((p, os.stat(p).st_mtime_ns, os.stat(p).st_ino) for p in files)


def _tls_context(files):
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    ctx.load_cert_chain(*files)
    return ctx


def check_cert():
    server = _WEB_SERVER
    if server is None or server.ssl_context is None:
        return
    files = tls_files()
    if not files:
        if setting("tls_cert") or setting("tls_key"):
            event("panel",0,"tls","error",False)
        return
    try:
        stamp = _tls_stamp(files)
        if stamp == server.tls_stamp:
            return
        new = _tls_context(files)
        if stamp != _tls_stamp(files):
            return
        server.ssl_context = new
        server.tls_stamp = stamp
        log.info("renewed panel certificate loaded")
    except (OSError, ValueError):
        event("panel",0,"tls","error",False)
        log.warning("could not refresh TLS, keeping the current certificate")


class PrefixMW:
    """مسیر مخفی پنل: همه چیز جز /sub/ فقط زیر /<path>/ در دسترس است"""
    def __init__(self, wsgi):
        self.wsgi = wsgi

    def __call__(self, env, start):
        pre = setting("panel_path")
        path = env.get("PATH_INFO", "")
        if pre and not path.startswith("/sub/"):
            p = "/" + pre
            if path == p or path.startswith(p + "/"):
                env["SCRIPT_NAME"] = p
                env["PATH_INFO"] = path[len(p):] or "/"
            else:
                start("404 Not Found", [("Content-Type", "text/plain")])
                return [b"Not Found"]
        return self.wsgi(env, start)


app.wsgi_app = PrefixMW(app.wsgi_app)


@app.before_request
def guard():
    if request.path.startswith("/sub/"):
        return
    allow = setting("allowed_ips")
    if allow:
        try:
            ip = ipaddress.ip_address(request.remote_addr or "")
            ok = any(ip in ipaddress.ip_network(n, strict=False) for n in allow.split(", ") if n)
        except Exception:
            ok = False
        if not ok:
            abort(403)


@app.after_request
def sec_headers(r):
    if request.path.startswith("/api/") and request.method != "GET" and 200 <= r.status_code < 300 and r.is_json:
        data = r.get_json(silent=True)
        if isinstance(data, dict) and data.get("ok") is True and data.get("warn"):
            # The durable operation succeeded. Do not prompt API clients to create it a second time.
            data.update(ok=False, partial=True, applied=False, status="partial")
            r.set_data(app.json.dumps(data) if hasattr(app,"json") else json.dumps(data))
            r.status_code = 202
            event("api",0,"partial","warn")
    if getattr(g, "sub_skipped", 0):
        r.headers["X-Sepi-Skipped"] = str(g.sub_skipped)
    if request.endpoint == "sub" and r.status_code == 404 and request.path == "/sub/diagnostic-no-user":
        r.headers["X-Sepi-Probe"] = "ok"
        r.headers["Cache-Control"] = "no-store"
    if request.endpoint in ("sub", "sub_custom", "sub_conf", "sub_qr", "sub_link_qr"):
        if 200 <= r.status_code < 300:
            web_count("sub_ok")
        elif r.status_code >= 500:
            web_count("sub_errors")
    h = r.headers
    if request.path.startswith(("/api/", "/sub/")) or r.mimetype == "text/html":
        h["Cache-Control"] = "no-store"
    h.setdefault("X-Frame-Options", "DENY")
    h.setdefault("X-Content-Type-Options", "nosniff")
    h.setdefault("Referrer-Policy", "no-referrer")
    h.setdefault("X-Robots-Tag", "noindex, nofollow")
    if r.mimetype == "text/html":
        h["Content-Security-Policy"] = ("default-src 'self'; script-src 'self' 'unsafe-inline'; style-src 'self' 'unsafe-inline'; "
                                       "img-src 'self' data:; font-src 'self' data:; frame-ancestors 'none'; base-uri 'none'; form-action 'self'")
    if RUN["tls"]:
        h["Strict-Transport-Security"] = "max-age=15552000"
    return r


@app.put("/api/panel")
@auth
def panel_save():
    d = body()
    port = num(d.get("port"), PANEL_PORT, 1, 65535, "پورت پنل")
    _reserve_existing()
    if port != RUN["port"] and port in _api_ports(0):
        raise Err("پورت برای ارتباط داخلی Xray یا MTProto رزرو شده است")
    if port != RUN["port"] and any("tcp" in ib_nets(r) for r in
                                  q("SELECT * FROM inbounds WHERE port=? AND COALESCE(node_id,0)=0", (port,))):
        raise Err("پورت برای یک اینباند TCP رزرو شده است")
    if port != RUN["port"] and not port_free(port):
        raise Err(f"پورت {port} روی سرور در حال استفاده است")
    domain = str(d.get("domain", "")).strip().lower()
    if domain and not re.fullmatch(r"[a-z0-9]([a-z0-9.\-]*[a-z0-9])?", domain):
        raise Err("دامنه نامعتبر است")
    path = str(d.get("path", "")).strip().strip("/")
    if path and (not re.fullmatch(r"[A-Za-z0-9_\-]{3,40}", path) or path in ("api", "sub")):
        raise Err("مسیر مخفی باید ۳ تا ۴۰ حرف انگلیسی/عدد/_/- باشد (و api یا sub نباشد)")
    cert, key = str(d.get("cert", "")).strip(), str(d.get("key", "")).strip()
    if cert or key:
        if not (cert and key):
            raise Err("مسیر گواهی و کلید هر دو لازم است")
        try:
            ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER).load_cert_chain(cert, key)
        except Exception as e:
            raise Err(f"گواهی/کلید معتبر نیست یا خوانده نمی‌شود: {e}")
    allow = check_cidrs(d.get("allowed_ips"), "IP مجاز")
    if allow:
        me = ipaddress.ip_address(request.remote_addr or "0.0.0.0")
        if not any(me in ipaddress.ip_network(n, strict=False) for n in allow.split(", ")):
            raise Err(f"آی‌پی فعلی شما ({me}) در لیست نیست؛ برای جلوگیری از قفل شدن ذخیره نشد")
    with transaction():
        for k, v in (("panel_port", port), ("panel_domain", domain), ("panel_path", path), ("tls_cert", cert),
                     ("tls_key", key), ("allowed_ips", allow)):
            set_setting(k, v)
    return jsonify(ok=True, url=panel_url())


@app.post("/api/panel/restart")
@auth
def panel_restart():
    url = panel_url()
    restart_later()
    return jsonify(ok=True, url=url)


@app.post("/api/panel/cert")
@auth
def panel_cert():
    d = body()
    domain = str(d.get("domain", "")).strip().lower()
    email = str(d.get("email", "")).strip()
    if not re.fullmatch(r"([a-z0-9]([a-z0-9\-]*[a-z0-9])?\.)+[a-z]{2,}", domain):
        raise Err("دامنه نامعتبر است")
    if not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", email):
        raise Err("ایمیل نامعتبر است")
    if not shutil.which("certbot"):
        raise Err("certbot نصب نیست: apt install certbot")
    rc, o, e = run(["certbot", "certonly", "--standalone", "--preferred-challenges", "http", "--non-interactive",
                    "--agree-tos", "-m", email, "-d", domain], timeout=240)
    if rc != 0:
        raise Err("certbot ناموفق بود (پورت 80 آزاد است؟ دامنه به این سرور اشاره می‌کند؟): " + (e or o).strip()[-350:])
    live = f"/etc/letsencrypt/live/{domain}"
    set_setting("tls_cert", f"{live}/fullchain.pem"); set_setting("tls_key", f"{live}/privkey.pem")
    set_setting("panel_domain", domain)
    return jsonify(ok=True)


@app.post("/api/panel/account")
@auth
def panel_account():
    d = body()
    if not check_login(admin_user(), str(d.get("current", ""))):
        raise Err("رمز فعلی اشتباه است")
    user = str(d.get("user") or admin_user()).strip()
    if not re.fullmatch(r"[A-Za-z0-9_.\-]{3,32}", user):
        raise Err("نام کاربری باید ۳ تا ۳۲ حرف انگلیسی/عدد باشد")
    if q("SELECT 1 FROM admins WHERE lower(username)=lower(?)", (user,), True):
        raise Err("این نام کاربری برای یکی از ادمین‌ها استفاده شده است")
    pw = str(d.get("password") or "")
    if pw:
        if len(pw) < 10 or pw == ADMIN_PASS:
            raise Err("رمز جدید باید حداقل ۱۰ کاراکتر و غیر از رمز پیش‌فرض باشد")
        set_setting("admin_hash", hash_pw(pw))
    set_setting("admin_user", user)
    v = secrets.token_hex(8)
    set_setting("sess_ver", v)          # همه‌ی نشست‌های دیگر باطل می‌شوند
    session["v"] = v
    return jsonify(ok=True)


@app.get("/api/obf/generate")
@auth
def obf_generate():
    return jsonify(gen_obf(request.args.get("v", "3") if request.args.get("v") in ("1", "2", "3") else "3"))


@app.get("/api/vless/check-dest")
@auth
def vless_check_dest():
    dest = str(request.args.get("dest", "")).strip()
    m = re.fullmatch(r"([A-Za-z0-9.\-]+)(?::(\d{1,5}))?", dest)
    if not m:
        raise Err("Dest نامعتبر است (مثال www.microsoft.com:443)")
    return jsonify(check_reality_dest(m.group(1), int(m.group(2) or 443)))


REALITY_CANDIDATES = [
    "www.microsoft.com", "www.apple.com", "www.cloudflare.com", "www.google.com", "www.amazon.com",
    "www.nvidia.com", "www.intel.com", "www.amd.com", "www.samsung.com", "www.lovelive-anime.jp",
    "addons.mozilla.org", "www.mozilla.org", "www.python.org", "www.speedtest.net", "www.ebay.com",
    "www.paypal.com", "www.tesla.com", "www.oracle.com", "www.ibm.com", "www.cisco.com",
    "www.adobe.com", "www.dell.com", "www.hp.com", "www.asus.com", "www.logitech.com",
    "www.sony.com", "www.zoom.us", "www.spotify.com", "www.office.com", "www.bing.com",
    "azure.microsoft.com", "learn.microsoft.com", "support.apple.com", "developer.apple.com",
    "swdist.apple.com", "icloud.com", "dl.google.com", "cdn.jsdelivr.net", "cdnjs.cloudflare.com",
    "ajax.googleapis.com", "fonts.googleapis.com", "github.com", "gitlab.com", "stackoverflow.com",
    "www.wikipedia.org", "www.yahoo.com", "www.linkedin.com", "www.booking.com", "www.airbnb.com",
    "www.cloudflare-dns.com", "one.one.one.one", "www.docker.com", "www.nginx.com", "www.ubuntu.com",
    "www.debian.org", "www.oracle.com", "aws.amazon.com", "www.salesforce.com", "www.vmware.com",
]


def _is_public_host(host):
    """جلوگیری از اسکن آی‌پی‌های داخلی/خصوصی (SSRF)"""
    try:
        for fam, _, _, _, sa in socket.getaddrinfo(host, None, type=socket.SOCK_STREAM):
            ip = ipaddress.ip_address(sa[0])
            if ip.is_private or ip.is_loopback or ip.is_link_local or ip.is_multicast or ip.is_reserved or ip.is_unspecified:
                return False
        return True
    except Exception:
        return False


def _scan_one(host, port):
    try:
        if not _is_public_host(host):
            return None
        best = None
        for _ in range(2):   # بهترین از دو بار تست (پینگ پایدارتر)
            r = check_reality_dest(host, port, timeout=4)
            if not r.get("ok"):
                return None
            if best is None or r["ms"] < best["ms"]:
                best = r
        best["dest"] = f"{host}:{port}"
        best["host"] = host
        return best
    except Exception:
        return None


def scan_reality_dests(items, workers=24):
    from concurrent.futures import ThreadPoolExecutor
    seen, targets = set(), []
    for it in items:
        m = re.fullmatch(r"([A-Za-z0-9.\-]{1,253})(?::(\d{1,5}))?", str(it).strip().lower())
        if not m:
            continue
        host, port = m.group(1), int(m.group(2) or 443)
        if not (1 <= port <= 65535) or (host, port) in seen:
            continue
        seen.add((host, port)); targets.append((host, port))
        if len(targets) >= 200:
            break
    with ThreadPoolExecutor(max_workers=workers) as ex:
        res = [r for r in ex.map(lambda t: _scan_one(*t), targets) if r]
    res.sort(key=lambda r: r["ms"])
    return dict(scanned=len(targets), found=len(res), results=res)


@app.post("/api/vless/scan-dests")
@auth
def vless_scan_dests():
    b = body()
    custom = b.get("domains")
    if isinstance(custom, str):
        custom = re.split(r"[\s,;]+", custom)
    items = [x for x in (custom or []) if str(x).strip()] or REALITY_CANDIDATES
    out = scan_reality_dests(items)
    out["results"] = out["results"][:40]
    return jsonify(out)


@app.get("/api/vless/keys")
@auth
def vless_keys():
    priv, pub = reality_keypair()
    return jsonify(private_key=priv, public_key=pub, short_id=gen_short_id(), uuid=str(uuid.uuid4()))


@app.post("/api/login")
def login():
    ip = request.remote_addr or "?"
    n, t = FAILS.get(ip, (0, now()))
    if now() - t > 300:
        n, t = 0, now()
    if n >= 6:
        return jsonify(error="تلاش‌های زیاد؛ چند دقیقه بعد دوباره امتحان کنید"), 429
    d = body()
    u, p = str(d.get("u", "")), str(d.get("p", ""))
    if check_login(u, p):
        FAILS.pop(ip, None)
        session.clear()
        session.permanent = True
        session["u"] = 1
        session["role"] = "super"
        session["v"] = setting("sess_ver", "0")
        return jsonify(ok=True, role="super")
    a = q("SELECT * FROM admins WHERE lower(username)=lower(?)", (u,), True)
    if a and check_pw(p, a["pass_hash"]):
        if not a["enabled"]:
            return jsonify(error="حساب شما غیرفعال شده است؛ با مدیر تماس بگیرید"), 403
        FAILS.pop(ip, None)
        session.clear()
        session.permanent = True
        session["u"] = 1
        session["role"] = "admin"
        session["aid"] = a["id"]
        session["av"] = a["ver"]
        x("UPDATE admins SET last_login=? WHERE id=?", (now(), a["id"]))
        return jsonify(ok=True, role="admin")
    with _FAIL_LOCK:
        FAILS[ip] = (n + 1, t)
    return jsonify(error="نام کاربری یا رمز اشتباه است"), 401


@app.post("/api/logout")
def logout():
    session.clear()
    return jsonify(ok=True)


# ------------------------------ تانل بک‌پک (BackPack) ------------------------------
# سمت ایران = [server] با نام N ؛ سمت خارج = [client] با نام N-kharej (همان قرارداد نام‌گذاری خود بک‌پک).
# پنل با SSH به سرور مقابل وصل می‌شود، بک‌پک را نصب می‌کند، کانفیگ و سرویس هر دو سمت را می‌نویسد
# و وضعیت را با «backpack tunnel status» می‌خواند.
BP_BIN = "/usr/local/bin/backpack"
BP_DIR = "/etc/backpack"
BP_REL = "https://github.com/AminMGMT/BackPack/releases/latest/download"
BP_NAME = re.compile(r"^[a-z0-9][a-z0-9-]{0,30}$")
BP_JOBS = collections.OrderedDict()
BP_MIN_TRAFFIC = 64 * 1024           # کمتر از این مقدار ترافیک جدید = «برقرار شد» ؛ بیشتر = «آنلاین»

with LOCK:
    _db.execute("""CREATE TABLE IF NOT EXISTS tunnels(
      name TEXT PRIMARY KEY, base TEXT, role TEXT, remote_ip TEXT, ssh_port INTEGER, ssh_user TEXT,
      remote_name TEXT, transport TEXT, tunnel_port INTEGER, ports TEXT, base_bytes INTEGER DEFAULT 0, created INTEGER)""")
ensure_cols("tunnels", {"iran_node": "INTEGER DEFAULT -1", "kharej_node": "INTEGER DEFAULT -1"})
# iran_node / kharej_node: هر سمت تانل → 0 = همین سرور (پنل) ، عدد مثبت = id نود ، -1 = سرور دستی با SSH (یا ردیف قدیمی)

BP_INSTALL = r"""
set -e
if [ -x /usr/local/bin/backpack ]; then echo "already: $(/usr/local/bin/backpack -v 2>&1 | head -1)"; exit 0; fi
case "$(uname -m)" in x86_64|amd64) A=amd64;; aarch64|arm64) A=arm64;; *) echo "معماری پشتیبانی نمی‌شود: $(uname -m)"; exit 1;; esac
T=$(mktemp -d); cd "$T"
F="backpack_linux_$A.tar.gz"
curl -fsSL --retry 2 --connect-timeout 10 --max-time 180 -o "$F" "%(rel)s/$F"
curl -fsSL --retry 2 --connect-timeout 10 --max-time 30 -o SHA256SUMS "%(rel)s/SHA256SUMS"
awk -v f="$F" '$2==f||$2=="*"f{print $1"  "f}' SHA256SUMS | sha256sum -c - >/dev/null
tar xzf "$F"
B=$(find . -type f -name backpack | head -1)
[ -n "$B" ] || { echo "فایل backpack داخل آرشیو نبود"; exit 1; }
mkdir -p /etc/backpack /root/BackPack/backups
install -m 0755 "$B" /usr/local/bin/backpack
echo /root/BackPack > /etc/backpack/install_path
cd /; rm -rf "$T"
echo "installed: $(/usr/local/bin/backpack -v 2>&1 | head -1)"
""" % {"rel": BP_REL}


class _Local:
    label = "این سرور"

    def run(self, script, timeout=120):
        return run(["bash", "-c", script], timeout=timeout)

    def put(self, path, data, mode=0o600):
        os.makedirs(os.path.dirname(path), exist_ok=True)
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, mode)
        with os.fdopen(fd, "wb") as f:
            f.write(data if isinstance(data, bytes) else data.encode())
        os.chmod(path, mode)

    def get(self, path):
        with open(path, "rb") as f:
            return f.read()

    def close(self):
        pass


class _Remote:
    label = "سرور مقابل"

    def __init__(self, host, port, user, pw, key=None):
        try:
            import paramiko
        except ImportError:
            run(["apt-get", "install", "-y", "python3-paramiko"], timeout=240)
            try:
                import paramiko
            except ImportError:
                raise Err("کتابخانه paramiko نصب نیست؛ روی سرور بزنید: apt install python3-paramiko")
        self.c = paramiko.SSHClient()
        self.c.set_missing_host_key_policy(paramiko.AutoAddPolicy())
        try:
            kw = dict(pkey=_pkey(key)) if key else dict(password=pw)
            self.c.connect(host, port=port, username=user, timeout=15, banner_timeout=20,
                           auth_timeout=20, look_for_keys=False, allow_agent=False, **kw)
        except paramiko.AuthenticationException:
            raise Err("نام کاربری یا رمز SSH اشتباه است")
        except Exception as e:
            raise Err(f"اتصال SSH برقرار نشد: {e}")

    def run(self, script, timeout=120):
        si, so, se = self.c.exec_command("bash -s", timeout=timeout)
        si.write(script); si.channel.shutdown_write()
        out = so.read().decode(errors="replace")
        err = se.read().decode(errors="replace")
        return so.channel.recv_exit_status(), out, err

    def put(self, path, data, mode=0o600):
        self.run(f"mkdir -p {os.path.dirname(path)}")
        sf = self.c.open_sftp()
        try:
            sf.get_channel().settimeout(60)
            with sf.open(path, "wb") as f:
                f.write(data if isinstance(data, bytes) else data.encode())
            sf.chmod(path, mode)
        finally:
            sf.close()

    def get(self, path):
        sf = self.c.open_sftp()
        try:
            sf.get_channel().settimeout(60)
            with sf.open(path, "rb") as f:
                return f.read()
        finally:
            sf.close()

    def close(self):
        try:
            self.c.close()
        except Exception:
            pass


class _NodeSess:
    """جلسه روی یک نودِ ثبت‌شده؛ از اتصال کش‌شده‌ی نود (کلید پنل) استفاده می‌کند، پس رمز SSH نمی‌خواهد و بسته هم نمی‌شود"""

    def __init__(self, n):
        self.n = n
        self.label = f"نود «{n['name']}»"

    def run(self, script, timeout=120):
        return node_call(self.n, lambda s: s.run(script, timeout=timeout))

    def put(self, path, data, mode=0o600):
        return node_call(self.n, lambda s: s.put(path, data, mode))

    def get(self, path):
        return node_call(self.n, lambda s: s.get(path))

    def close(self):
        pass


def tun_ends(m):
    """(سمت ایران، سمت خارج) یک ردیف جدول tunnels؛ 0 = همین سرور، >0 = id نود، -1 = سرور دستی با SSH"""
    i = -1 if m["iran_node"] is None else int(m["iran_node"])
    k = -1 if m["kharej_node"] is None else int(m["kharej_node"])
    if i == -1 and k == -1:                     # ردیف‌های قدیمی (قبل از قابلیت نود)
        return (0, -1) if m["role"] == "iran" else (-1, 0)
    return i, k


def tun_host(m):
    """سمتی که وضعیت و دکمه‌های کارت از آن خوانده می‌شود: (end, نام سرویس). اولویت: همین سرور ← نود سمت ایران ← نود سمت خارج"""
    ie, ke = tun_ends(m)
    base = m["base"]
    if ie == 0:
        return 0, base
    if ke == 0:
        return 0, base + "-kharej"
    if ie > 0:
        return ie, base
    return ke, base + "-kharej"


def bp_toml_server(name, port, token, ports, udp):
    pl = "".join(f'    {json.dumps(p)},\n' for p in ports)
    return (f'# Generated by backpack — do not edit while the service is running.\n# name = "{name}"\n\n[server]\n'
            f'bind_addr = "0.0.0.0:{port}"\ntransport = "stealth"\npreset = "turbo"\ntoken = {json.dumps(token)}\n'
            f'channel_size = 4096\nkeepalive_period = 75\nnodelay = true\nheartbeat = 40\nlog_level = "info"\n'
            f'so_rcvbuf = 8388608\nso_sndbuf = 8388608\naccept_udp = {"true" if udp else "false"}\n'
            f'proxy_protocol = false\nsniffer = false\nports = [\n{pl}]\n')


def bp_toml_client(name, addr, token):
    return (f'# Generated by backpack — do not edit while the service is running.\n# name = "{name}"\n\n[client]\n'
            f'remote_addr = {json.dumps(addr)}\ntransport = "stealth"\npreset = "turbo"\ntoken = {json.dumps(token)}\n'
            f'connection_pool = 8\naggressive_pool = false\nkeepalive_period = 75\nnodelay = true\nretry_interval = 3\n'
            f'dial_timeout = 10\nlog_level = "info"\nso_rcvbuf = 8388608\nso_sndbuf = 8388608\nsniffer = false\n')


def bp_unit(name):
    return (f"[Unit]\nDescription=Backpack Tunnel ({name})\nAfter=network.target\n\n[Service]\nType=simple\n"
            f"ExecStart={BP_BIN} -c {BP_DIR}/{name}.toml\nRestart=always\nRestartSec=3\nLimitNOFILE=1048576\n\n"
            f"[Install]\nWantedBy=multi-user.target\n")


def bp_remove_script(name):
    return (f"systemctl disable --now backpack-{name} >/dev/null 2>&1; "
            f"rm -f /etc/systemd/system/backpack-{name}.service {BP_DIR}/{name}.toml {BP_DIR}/{name}.metrics.json; "
            f"systemctl daemon-reload")


def bp_status(name):
    rc, o, _ = run([BP_BIN, "tunnel", "status", name, "--json"], timeout=15)
    try:
        return json.loads(o)
    except Exception:
        return None


def bp_list():
    if not os.path.exists(BP_BIN):
        return None
    rc, o, _ = run([BP_BIN, "tunnel", "list", "--json"], timeout=20)
    try:
        d = json.loads(o)
    except Exception:
        return []
    if isinstance(d, dict):
        d = d.get("tunnels") or []
    return [t for t in d if isinstance(t, dict) and t.get("name")]


def bp_phase(t, base):
    if str(t.get("state")) != "online":
        return "down"
    tr = t.get("traffic") or {}
    total = int(tr.get("bytes_in") or 0) + int(tr.get("bytes_out") or 0)
    return "online" if total - int(base or 0) >= BP_MIN_TRAFFIC else "ready"


def bp_open_fw(sess, ports, udp):
    cmds = []
    for p in ports:
        p = p.replace("-", ":")
        cmds.append(f"ufw allow {p}/tcp >/dev/null")
        if udp:
            cmds.append(f"ufw allow {p}/udp >/dev/null")
    sess.run('command -v ufw >/dev/null && ufw status 2>/dev/null | grep -q "Status: active" && { '
             + "; ".join(cmds) + "; } || true", timeout=40)


def bp_status_on(sess, name):
    if isinstance(sess, _Local):
        return bp_status(name)
    rc, o, _ = sess.run(f"{BP_BIN} tunnel status {shlex.quote(name)} --json", timeout=25)
    try:
        return json.loads(o)
    except Exception:
        return None


def bp_job(j, d):
    """کار اصلی ساخت تانل؛ در یک ترد جدا اجرا می‌شود و مراحل را در j['steps'] می‌نویسد.
    هر سمت تانل می‌تواند همین سرور (0)، یک نودِ ثبت‌شده (>0، بدون رمز) یا یک سرور دستی با SSH (-1) باشد."""
    steps = j["steps"]
    made = []            # [(sess, service_name)] برای پاک‌سازی در صورت شکست
    rs = None
    loc = _Local()

    def step(t):
        s = {"t": t, "s": "run", "m": ""}
        steps.append(s)
        return s

    def ok(s, m=""):
        s["s"] = "ok"; s["m"] = m

    try:
        ie, ke = d["iran"], d["kharej"]
        base = d["name"]
        iname, kname = base, base + "-kharej"
        nodes = {}

        def mk(e):
            nonlocal rs
            if e == 0:
                return loc
            if e > 0:
                n = q("SELECT * FROM nodes WHERE id=?", (e,), True)
                if not n:
                    raise Err("نودِ انتخاب‌شده پیدا نشد")
                nodes[e] = n
                return _NodeSess(n)
            rs = _Remote(d["remote_ip"], d["ssh_port"], d["ssh_user"], d["ssh_pass"])
            return rs

        s = step("اتصال به سرورها")
        iran, kharej = mk(ie), mk(ke)
        info, msgs = {}, []
        for sess in (iran, kharej):
            if sess is loc:
                continue
            rc, o, e = sess.run('id -u; uname -m; echo "${SSH_CONNECTION%% *}"')
            f = o.split()
            if len(f) < 2 or f[0] != "0":
                raise Err(f"کاربر SSH روی {sess.label} باید root باشد")
            info[sess] = f
            msgs.append(f"{sess.label} ({f[1]})")
        ok(s, "متصل شد: " + "، ".join(msgs))

        # سمتی که پنل وضعیتش را بعداً می‌خواند: همین سرور، وگرنه یکی از نودها (سرور دستی بعد از ساخت در دسترس نیست)
        cand = [(ie, iran, iname), (ke, kharej, kname)]
        hend, hsess, hname = next((c for c in cand if c[0] == 0), None) or next(c for c in cand if c[0] > 0)

        s = step("بررسی تداخل نام و پورت")
        old = q("SELECT * FROM tunnels WHERE name=?", (hname,), True)
        if old and tun_host(old)[0] != hend:
            raise Err(f"یک تانل دیگر با نام «{hname}» در پنل ثبت شده؛ نام دیگری بدهید")
        for sess, nm in ((iran, iname), (kharej, kname)):
            if sess.run(f"test -e {BP_DIR}/{nm}.toml")[0] == 0:
                raise Err(f"روی {sess.label} از قبل تانلی با نام «{nm}» وجود دارد")
        rc, o, _ = iran.run("ss -Hltn | awk '{print $4}' | sed 's/.*://' | sort -u")
        busy = set(o.split())
        need = [str(d["tunnel_port"])] + [p.split("=")[0] for p in d["ports"] if p.split("=")[0].isdigit()]
        for p in need:
            if p in busy:
                raise Err(f"پورت {p} روی {iran.label} (سمت ایران) در حال استفاده است")
        ok(s)

        s = step("نصب بک‌پک روی هر دو سرور")
        res = {}
        for sess in (iran, kharej):
            rc, o, e = sess.run(BP_INSTALL, timeout=300)
            res[sess] = (rc == 0, (o + e).strip().splitlines()[-1:] or [""])
        if not res[iran][0] and not res[kharej][0]:
            raise Err("نصب بک‌پک روی هر دو سرور ناموفق بود: " + res[iran][1][0] + " | " + res[kharej][1][0])
        if not (res[iran][0] and res[kharej][0]):
            src, dst = (iran, kharej) if res[iran][0] else (kharej, iran)
            if src.run("uname -m")[1].strip() != dst.run("uname -m")[1].strip():
                raise Err(f"نصب روی {dst.label} نشد (به GitHub دسترسی ندارد) و معماری دو سرور فرق دارد")
            dst.run(f"mkdir -p {BP_DIR} /root/BackPack/backups")
            dst.put(BP_BIN, src.get(BP_BIN), 0o755)
            dst.run(f"echo /root/BackPack > {BP_DIR}/install_path")
            ok(s, f"روی {dst.label} از طریق کپی از {src.label} نصب شد")
        else:
            ok(s, "نصب شد")
        for sess in (iran, kharej):
            if sess.run(f"{BP_BIN} -v")[0] != 0:
                raise Err(f"بک‌پک روی {sess.label} اجرا نمی‌شود")

        s = step("ساخت کانفیگ و سرویس هر دو سمت")
        token = "".join(secrets.choice(string.ascii_letters + string.digits) for _ in range(64))
        if d["my_ip"]:
            my_ip = d["my_ip"]
        elif ie == 0:                       # آی‌پی پنل از دید سرور مقابل (SSH_CONNECTION)
            fk = info.get(kharej) or []
            my_ip = fk[2] if len(fk) > 2 else ""
        elif ie > 0:
            my_ip = nodes[ie]["address"]
        else:
            my_ip = d["remote_ip"]
        if not my_ip:
            raise Err("آی‌پی سرور ایران تشخیص داده نشد؛ در فرم وارد کنید")
        addr = f"[{my_ip}]:{d['tunnel_port']}" if ":" in my_ip else f"{my_ip}:{d['tunnel_port']}"
        plan = ((iran, iname, bp_toml_server(iname, d["tunnel_port"], token, d["ports"], d["udp"])),
                (kharej, kname, bp_toml_client(kname, addr, token)))
        for sess, nm, toml in plan:
            sess.put(f"{BP_DIR}/{nm}.toml", toml, 0o600)
            made.append((sess, nm))
            rc, o, e = sess.run(f"{BP_BIN} check -c {BP_DIR}/{nm}.toml")
            if rc != 0:
                raise Err(f"کانفیگ روی {sess.label} معتبر نیست: {(o + e).strip()[:300]}")
            sess.put(f"/etc/systemd/system/backpack-{nm}.service", bp_unit(nm), 0o644)
        ok(s)

        s = step("باز کردن پورت‌ها در فایروال (اگر ufw فعال باشد)")
        bp_open_fw(iran, [str(d["tunnel_port"])] + [p.split("=")[0] for p in d["ports"]], d["udp"])
        ok(s)

        s = step("راه‌اندازی سرویس‌ها (اول ایران، بعد خارج)")
        for sess, nm, _t in plan:
            rc, o, e = sess.run(f"systemctl daemon-reload && systemctl enable --now backpack-{nm}")
            if rc != 0:
                raise Err(f"راه‌اندازی سرویس روی {sess.label} ناموفق بود: {(o + e).strip()[:300]}")
        ok(s)

        s = step("انتظار برای برقراری تانل")
        t0, st = time.time(), None
        while time.time() - t0 < 75:
            try:
                st = bp_status_on(hsess, hname)
            except Err:
                st = None
            if st and st.get("state") == "online":
                break
            time.sleep(2)
        if st and st.get("state") == "online":
            tr = st.get("traffic") or {}
            bb = int(tr.get("bytes_in") or 0) + int(tr.get("bytes_out") or 0)
            ok(s, "تانل برقرار شد ✔")
            j["state"] = "done"
        else:
            s["s"] = "warn"
            s["m"] = "سرویس‌ها بالا آمدند ولی هنوز اتصال برقرار نشد: " + str((st or {}).get("detail") or "نامشخص")
            bb = 0
            j["state"] = "warn"
        role = "iran" if ie == 0 else "kharej" if ke == 0 else ""
        peer = ke if ie == 0 else ie if ke == 0 else ke
        remote_ip = d["remote_ip"] if -1 in (ie, ke) else (nodes[peer]["address"] if peer > 0 else "")
        x("""INSERT OR REPLACE INTO tunnels(name,base,role,remote_ip,ssh_port,ssh_user,remote_name,transport,tunnel_port,ports,base_bytes,created,iran_node,kharej_node)
             VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
          (hname, base, role, remote_ip, d["ssh_port"], d["ssh_user"], kname if hname == iname else iname, "stealth",
           d["tunnel_port"], ", ".join(d["ports"]), bb, now(), ie, ke))
        BP_NODE_CACHE.clear()
        made.clear()
    except Exception as e:
        log.warning("bp_job: %s", e)
        for s_ in steps:
            if s_["s"] == "run":
                s_["s"] = "err"; s_["m"] = str(e)
        if not steps or steps[-1]["s"] != "err":
            steps.append({"t": "خطا", "s": "err", "m": str(e)})
        for sess, nm in made:
            try:
                sess.run(bp_remove_script(nm))
            except Exception:
                pass
        j["state"] = "failed"
    finally:
        if rs:
            rs.close()


def bp_end(v, label):
    v = str(v or "").strip()
    if v == "local":
        return 0
    if v == "ssh":
        return -1
    m = re.fullmatch(r"node:(\d+)", v)
    if m:
        nid = int(m.group(1))
        if not q("SELECT 1 FROM nodes WHERE id=?", (nid,), True):
            raise Err(f"نودِ سمت {label} پیدا نشد")
        return nid
    raise Err(f"سرور سمت {label} را انتخاب کنید")


def bp_parse_new(d):
    iv, kv = d.get("iran"), d.get("kharej")
    if not iv and not kv:                       # سازگاری با فرم قدیمی (role + سرور مقابل با SSH)
        role = str(d.get("role") or "")
        if role not in ("iran", "kharej"):
            raise Err("سرور ایران و سرور خارج را انتخاب کنید")
        iv, kv = ("local", "ssh") if role == "iran" else ("ssh", "local")
    ie, ke = bp_end(iv, "ایران"), bp_end(kv, "خارج")
    if ie == ke:
        raise Err("فقط یکی از دو سمت می‌تواند سرور دستی (SSH) باشد" if ie == -1
                  else "سمت ایران و سمت خارج نباید یک سرور باشند")
    name = str(d.get("name") or "").strip().lower()
    if not BP_NAME.fullmatch(name) or name.endswith("-kharej"):
        raise Err("نام تانل: فقط حرف کوچک انگلیسی، عدد و - (حداکثر ۳۱ کاراکتر) و بدون -kharej در انتها")
    host, user, pw = "", "root", ""
    if -1 in (ie, ke):
        host = str(d.get("remote_ip") or "").strip()
        if not re.fullmatch(r"[A-Za-z0-9.\-:]{3,253}", host):
            raise Err("آی‌پی یا آدرس سرور دستی نامعتبر است")
        user = str(d.get("ssh_user") or "root").strip()
        if not re.fullmatch(r"[A-Za-z0-9_.\-]{1,32}", user):
            raise Err("نام کاربری SSH نامعتبر است")
        pw = str(d.get("ssh_pass") or "")
        if not pw:
            raise Err("رمز SSH سرور دستی را وارد کنید")
    my_ip = str(d.get("my_ip") or "").strip()
    if my_ip:
        try:
            ipaddress.ip_address(my_ip)
        except Exception:
            raise Err("آی‌پی عمومی سرور ایران نامعتبر است")
    ports = []
    for p in re.split(r"[,\s]+", str(d.get("ports") or "").strip()):
        if not p:
            continue
        m = re.fullmatch(r"(\d{1,5})(?:-(\d{1,5}))?(?:=([A-Za-z0-9.\-:\[\]]+))?", p)
        if not m or not all(1 <= int(v) <= 65535 for v in m.groups()[:2] if v):
            raise Err(f"پورت «{p}» نامعتبر است (نمونه: 443 یا 443,8443 یا 443=127.0.0.1:2096)")
        if m[2] and int(m[2]) < int(m[1]):
            raise Err("ابتدای بازهٔ پورت باید کوچک‌تر یا مساوی انتهای آن باشد")
        if m[3] and not _fallback_port(m[3]):
            raise Err("پورت مقصد تانل یا آدرس آن نامعتبر است")
        ports.append(p)
    if not ports:
        raise Err("حداقل یک پورت برای عبور از تانل وارد کنید")
    return dict(iran=ie, kharej=ke, name=name, remote_ip=host, my_ip=my_ip, ssh_user=user, ssh_pass=pw,
                ssh_port=num(d.get("ssh_port"), 22, 1, 65535, "پورت SSH"),
                tunnel_port=num(d.get("tunnel_port"), 8719, 1, 65535, "پورت تانل"), ports=ports, udp=bool(d.get("udp")))


BP_NODE_CACHE = {}       # id نود → (زمان، لیست تانل‌ها یا None، پیام خطا)؛ برای اینکه رفرش ۵ثانیه‌ی صفحه به SSH نودها فشار نیاورد


def bp_node_list(n):
    c = BP_NODE_CACHE.get(n["id"])
    if c and time.time() - c[0] < 8:
        return c[1], c[2]
    st = NODE_STATE.get(n["id"]) or {}
    if st and not st.get("ok", True):
        r = (time.time(), None, "نود در دسترس نیست: " + str(st.get("err") or "")[:120])
    else:
        try:
            rc, o, e = node_call(n, lambda s: s.run(
                f"if [ -x {BP_BIN} ]; then {BP_BIN} tunnel list --json; else echo '[]'; fi", timeout=25))
            try:
                dd = json.loads(o)
            except Exception:
                dd = []
            if isinstance(dd, dict):
                dd = dd.get("tunnels") or []
            r = (time.time(), [t for t in dd if isinstance(t, dict) and t.get("name")], "")
        except Err as exc:
            r = (time.time(), None, str(exc)[:160])
    BP_NODE_CACHE[n["id"]] = r
    return r[1], r[2]


def bp_fetch(n):
    nid = n["id"]
    with _NODE_G:
        if nid in _BP_FETCHES:
            return _BP_FETCHES[nid]
        done, result = _BP_FETCHES[nid] = (threading.Event(), [])

    def fetch():
        try:
            result.append(bp_node_list(n))
        except Exception:
            log.exception("tunnel status")
            result.append((None, "خطا در بررسی تانل"))
        finally:
            done.set()
            with _NODE_G:
                _BP_FETCHES.pop(nid, None)
    try:
        threading.Thread(target=fetch, daemon=True).start()
    except Exception:
        result.append((None, "امکان شروع بررسی تانل نیست"))
        done.set()
        with _NODE_G:
            _BP_FETCHES.pop(nid, None)
        raise
    return done, result


@app.get("/api/tunnels")
@auth
def tun_list():
    lst = bp_list()
    rows = q("SELECT * FROM tunnels")
    nodes = {n["id"]: n for n in q("SELECT * FROM nodes")}

    def lab(e, m):
        if e == 0:
            return "این سرور"
        if e > 0:
            n = nodes.get(e)
            return f"نود «{n['name']}»" if n else "نودِ حذف‌شده"
        return m["remote_ip"] or "سرور دستی"

    def extra(m):
        ie, ke = tun_ends(m)
        peer = ke if ie == 0 else ie if ke == 0 else None
        return dict(managed=True, needs_pw=-1 in (ie, ke),
                    remote_ip=lab(peer, m) if peer is not None else "",
                    route=f"ایران: {lab(ie, m)} ← خارج: {lab(ke, m)}")

    local_meta, node_rows = {}, {}
    for r in rows:
        end, svc = tun_host(r)
        if end == 0:
            local_meta[r["name"]] = r
        else:
            node_rows.setdefault(end, []).append((svc, r))
    out = []
    for t in lst or []:
        m = local_meta.get(t["name"])
        t = dict(t)
        t["phase"] = bp_phase(t, m["base_bytes"] if m else 0)
        t["managed"], t["remote_ip"], t["host"] = bool(m), "", 0
        if m:
            t.update(extra(m))
        out.append(t)
    # Share one in-flight query per node across dashboard refreshes.
    jobs = {e: bp_fetch(nodes[e]) for e in node_rows if e in nodes}
    deadline = time.monotonic() + 30
    res = {}
    for e, (done, result) in jobs.items():
        if done.wait(max(0, deadline - time.monotonic())):
            res[e] = result[0]
        else:
            res[e] = (None, "پاسخ نود بیش از ۳۰ ثانیه طول کشید")
    for e, items in node_rows.items():
        n = nodes.get(e)
        nl, err = res.get(e, (None, "" if n else "نودِ این تانل از پنل حذف شده"))
        for svc, r in items:
            t = next((a for a in (nl or []) if a["name"] == svc), None)
            if t is None:
                t = dict(name=svc, role="server" if svc == r["base"] else "client", state="unknown", transport="stealth",
                         detail=err or "تانل روی نود پیدا نشد")
            t = dict(t)
            t["phase"] = bp_phase(t, r["base_bytes"])
            t.update(extra(r))
            t["host"], t["host_name"] = e, (n["name"] if n else "حذف‌شده")
            out.append(t)
    return jsonify(installed=lst is not None, tunnels=out)


@app.post("/api/tunnels")
@auth
def tun_create():
    d = bp_parse_new(body())
    for j in BP_JOBS.values():
        if j["state"] == "run":
            raise Err("یک تانل دیگر در حال ساخت است؛ صبر کنید")
    jid = secrets.token_hex(6)
    j = {"state": "run", "steps": [], "name": d["name"]}
    BP_JOBS[jid] = j
    while len(BP_JOBS) > 20:
        BP_JOBS.popitem(last=False)
    threading.Thread(target=bp_job, args=(j, d), daemon=True).start()
    return jsonify(ok=True, job=jid)


@app.get("/api/tunnels/job/<jid>")
@auth
def tun_job(jid):
    j = BP_JOBS.get(jid)
    if not j:
        raise Err("کار پیدا نشد")
    return jsonify(state=j["state"], steps=j["steps"], name=j["name"])


def _tun_node(nid):
    n = q("SELECT * FROM nodes WHERE id=?", (nid,), True)
    if not n:
        raise Err("نودِ این تانل پیدا نشد")
    return n


@app.post("/api/tunnels/<name>/<action>")
@auth
def tun_action(name, action):
    if not BP_NAME.fullmatch(name) or action not in ("start", "stop", "restart"):
        raise Err("درخواست نامعتبر")
    nid = num(request.args.get("node"), 0, 0, None, "نود")
    if nid:
        n = _tun_node(nid)
        rc, o, e = node_call(n, lambda s: s.run(f"systemctl {action} backpack-{name}", timeout=40))
        BP_NODE_CACHE.pop(nid, None)
    else:
        rc, o, e = run(["systemctl", action, f"backpack-{name}"], timeout=40)
    if rc != 0:
        raise Err((e or o or "خطا").strip()[:300])
    return jsonify(ok=True)


@app.delete("/api/tunnels/<name>")
@auth
def tun_delete(name):
    if not BP_NAME.fullmatch(name):
        raise Err("نام نامعتبر")
    d = body()
    nid = num(request.args.get("node"), 0, 0, None, "نود")
    m = q("SELECT * FROM tunnels WHERE name=?", (name,), True)
    if m and tun_host(m)[0] != nid:
        m = None
    if not m:
        if nid:
            raise Err("تانل ثبت‌شده‌ی این نود پیدا نشد")
        run(["bash", "-c", bp_remove_script(name)], timeout=40)          # تانل بدون ثبت در پنل: فقط همین سرور
        return jsonify(ok=True, warn="")
    warn = []
    pw = str(d.get("ssh_pass") or "")
    ie, ke = tun_ends(m)
    for end, svc in ((ie, m["base"]), (ke, m["base"] + "-kharej")):
        rs = None
        try:
            if end == 0:
                run(["bash", "-c", bp_remove_script(svc)], timeout=40)
            elif end > 0:
                n = q("SELECT * FROM nodes WHERE id=?", (end,), True)
                if not n:
                    warn.append(f"نودِ سرویس «backpack-{svc}» از پنل حذف شده؛ آن را روی خود سرور پاک کنید")
                else:
                    node_call(n, lambda s, sv=svc: s.run(bp_remove_script(sv), timeout=40))
            elif pw:
                rs = _Remote(m["remote_ip"], m["ssh_port"], m["ssh_user"], pw)
                rs.run(bp_remove_script(svc))
            else:
                warn.append(f"سرویس «backpack-{svc}» روی سرور دستی حذف نشد؛ خودتان آن را حذف کنید")
        except Exception as e:
            warn.append(f"حذف «{svc}» ناموفق بود: {e}")
        finally:
            if rs:
                rs.close()
    BP_NODE_CACHE.clear()
    x("DELETE FROM tunnels WHERE name=?", (name,))
    return jsonify(ok=True, warn=" — ".join(warn))


# ------------------------------ نودها (Xray روی سرورهای دیگر) ------------------------------
# نود = یک سرور جدا که پنل با SSH به آن وصل می‌شود و اینباندهای VLESS را روی آن اجرا می‌کند.
# رمز SSH فقط یک‌بار (هنگام افزودن) برای نصب کلید پنل روی نود استفاده می‌شود و ذخیره نمی‌شود؛
# بعد از آن، پنل با همان کلید به نود وصل می‌شود. خود پنل هم «نود اصلی» حساب می‌شود (node_id=0).
NODE_JOBS = collections.OrderedDict()
NODE_STATE = {}            # id نود → dict(ok, ts, err, up={نام اینباند: bool}, ver)
NODE_DIRTY = set()         # اینباندهایی که اعمالشان روی نود نشد؛ بعد از وصل شدن نود دوباره امتحان می‌شود
_NODE_CONN, _NODE_LK, _NODE_G = {}, {}, threading.Lock()
_NODE_CHECKS = set()
_BP_FETCHES = {}

XRAY_NODE_INSTALL = r"""
set -e
XB=$(command -v xray 2>/dev/null || true)
if [ -z "$XB" ] && [ -x /usr/local/bin/xray ]; then XB=/usr/local/bin/xray; fi
if [ -n "$XB" ]; then echo "BIN=$XB"; "$XB" version | head -1; exit 0; fi
case "$(uname -m)" in x86_64|amd64) A=64;; aarch64|arm64) A=arm64-v8a;; armv7l) A=arm32-v7a;; i686|i386) A=32;; s390x) A=s390x;; *) echo "معماری پشتیبانی نمی‌شود: $(uname -m)"; exit 3;; esac
command -v curl >/dev/null 2>&1 || { apt-get update -qq >/dev/null 2>&1 || true; apt-get install -y -qq curl ca-certificates >/dev/null 2>&1 || true; }
T=$(mktemp -d); cd "$T"
curl -fsSL --retry 2 --connect-timeout 10 --max-time 240 -o x.zip "https://github.com/XTLS/Xray-core/releases/latest/download/Xray-linux-$A.zip" || { echo "دانلود از GitHub ناموفق بود"; exit 4; }
if command -v unzip >/dev/null 2>&1; then unzip -o -q x.zip xray; else python3 -c "import zipfile; zipfile.ZipFile('x.zip').extract('xray')"; fi
install -m 0755 xray /usr/local/bin/xray
cd /; rm -rf "$T"
echo "BIN=/usr/local/bin/xray"; /usr/local/bin/xray version | head -1
"""


def _paramiko():
    try:
        import paramiko
    except ImportError:
        run(["apt-get", "install", "-y", "python3-paramiko"], timeout=240)
        try:
            import paramiko
        except ImportError:
            raise Err("کتابخانه paramiko نصب نیست؛ روی سرور بزنید: apt install python3-paramiko")
    return paramiko


def _pkey(pem):
    p = _paramiko()
    for cls in (p.ECDSAKey, p.RSAKey, p.Ed25519Key):
        try:
            return cls.from_private_key(io.StringIO(pem))
        except Exception:
            continue
    raise Err("کلید SSH پنل خوانده نشد")


def node_key():
    """کلید SSH مخصوص پنل (یک‌بار ساخته می‌شود)؛ کلید عمومی‌اش روی هر نود نصب می‌شود"""
    k = setting("node_ssh_key")
    if k:
        return k
    p = _paramiko()
    try:
        key = p.ECDSAKey.generate()
    except Exception:
        key = p.RSAKey.generate(3072)
    buf = io.StringIO()
    key.write_private_key(buf)
    set_setting("node_ssh_key", buf.getvalue())
    return buf.getvalue()


def node_pub():
    k = _pkey(node_key())
    return f"{k.get_name()} {k.get_base64()} sepipanel"


def _node_lock(nid):
    with _NODE_G:
        return _NODE_LK.setdefault(nid, threading.RLock())


def node_drop(nid):
    c = _NODE_CONN.pop(nid, None)
    if c is not None:
        c.close()


def node_sess(n):
    nid = n["id"]
    c = _NODE_CONN.get(nid)
    if c is not None:
        try:
            tr = c.c.get_transport()
            if tr is not None and tr.is_active():
                return c
        except Exception:
            pass
        node_drop(nid)
    c = _Remote(n["address"], n["ssh_port"], n["ssh_user"], None, key=node_key())
    _NODE_CONN[nid] = c
    return c


def node_call(n, fn):
    """fn(sess) را روی اتصال کش‌شدهٔ نود اجرا می‌کند؛ اگر اتصال افتاده بود یک‌بار دوباره وصل می‌شود"""
    with _node_lock(n["id"]):
        last = None
        for _ in range(2):
            s = node_sess(n)             # اتصال/احراز هویت ناموفق → Err
            try:
                return fn(s)
            except (socket.timeout, TimeoutError):
                node_drop(n["id"])
                raise Err(f"نود «{n['name']}» جواب نداد (timeout)")
            except Err:
                raise
            except Exception as e:
                last = e
                node_drop(n["id"])
                log.warning("node %s: %s", n["name"], e)
        raise Err(f"ارتباط با نود «{n['name']}» قطع شد: {str(last)[:150]}")


def node_up(ib):
    st = NODE_STATE.get(ib_node(ib)) or {}
    return bool(st.get("ok") and now()-st.get("ts",0)<120 and (st.get("up") or {}).get(ib["name"]))


def node_fw_script(ib, add):
    port = int(ib["port"])
    ufw = "command -v ufw >/dev/null 2>&1 && ufw status 2>/dev/null | grep -q 'Status: active'"
    parts = []
    for net in xray_nets(ib):
        if add:
            parts.append(f"command -v iptables >/dev/null 2>&1 && ! iptables -C INPUT -p {net} --dport {port} -j ACCEPT 2>/dev/null "
                         f"&& iptables -I INPUT -p {net} --dport {port} -j ACCEPT; {ufw} && ufw allow {port}/{net} >/dev/null 2>&1")
        else:
            parts.append(f"command -v iptables >/dev/null 2>&1 && while iptables -C INPUT -p {net} --dport {port} -j ACCEPT 2>/dev/null; "
                         f"do iptables -D INPUT -p {net} --dport {port} -j ACCEPT; done; {ufw} && ufw delete allow {port}/{net} >/dev/null 2>&1")
    return "; ".join(parts) + "; true"


def apply_vless_remote(ib, restart=False):
    """همان کار apply_vless ولی روی نود (از طریق SSH). برمی‌گرداند: رشته‌ی خطا یا ''"""
    name, nid = ib["name"], ib_node(ib)
    n = q("SELECT * FROM nodes WHERE id=?", (nid,), True)
    if not n:
        return f"{name}: نودِ این اینباند پیدا نشد"
    if not ib["enabled"]:
        return vless_teardown_remote(ib) or ""
    try:
        cfg = xray_build(ib)
    except Exception as ex:
        return f"{name}: کانفیگ Xray ساخته نشد — {ex}"
    path, unit, xb = xray_path(ib), xray_unit(ib), n["xray_bin"] or XRAY_BIN
    new_path, add_path = path[:-5] + ".new.json", path[:-5] + ".add.json"      # پسوند .json لازم است تا Xray فرمت را بشناسد
    qp, qn, qa, qu, qx = (shlex.quote(v) for v in (path, new_path, add_path, unit, xb))
    text = json.dumps(cfg, indent=2, ensure_ascii=False)
    aport = cfg["inbounds"][0]["port"]
    new_users = cfg["inbounds"][1]["settings"]["clients"]

    def job(s):
        rc, o, _ = s.run(f"cat {qp} 2>/dev/null; echo '@@UP'; systemctl is-active --quiet {qu} && echo 1 || echo 0; "
                         f"echo '@@UNIT'; test -f {shlex.quote(XRAY_UNIT)} && echo 1 || echo 0")
        old_txt, _, tail = o.partition("@@UP")
        up_txt, _, unit_txt = tail.partition("@@UNIT")
        up, has_unit = up_txt.strip() == "1", unit_txt.strip() == "1"
        try:
            old = json.loads(old_txt) if old_txt.strip() else None
        except Exception:
            old = None
        s.put(new_path, text, 0o600)
        rc, o, e = s.run(f"{qx} run -test -c {qn}", timeout=40)
        if rc != 0:
            s.run(f"rm -f {qn}")
            return f"{name}: کانفیگ Xray روی نود معتبر نیست — {(e or o).strip()[-300:]}"
        rc, _, _ = s.run(f"mv -f {qn} {qp}")
        if rc:
            s.run(f"rm -f {qn}")
            return f"{name}: ذخیرهٔ کانفیگ روی نود ناموفق بود"
        if not has_unit:
            s.put(XRAY_UNIT, xray_unit_text(xb), 0o644)
            s.run("systemctl daemon-reload")
        if ib["auto_rules"]:
            s.run(node_fw_script(ib, True))
        need = restart or not up or old is None or xray_shape(old) != xray_shape(cfg)
        if not need:
            old_ids = {_ukey(u) for i in old["inbounds"] if i.get("protocol") in XP for u in i["settings"]["clients"]}
            new_ids = {_ukey(u) for u in new_users}
            if old_ids - new_ids:
                need = True          # حذف کاربر → ری‌استارت تا اتصال‌های بازِ او قطع شود
            elif new_ids - old_ids:
                add = xray_adu_payload(cfg, [u for u in new_users if _ukey(u) not in old_ids])
                s.put(add_path, json.dumps(add), 0o600)
                rc, _, _ = s.run(f"{qx} api adu -s=127.0.0.1:{aport} {qa}; r=$?; rm -f {qa}; exit $r", timeout=20)
                need = rc != 0
        if need:
            rc, o, e = s.run(f"systemctl enable {qu} >/dev/null 2>&1; systemctl restart {qu} || exit 1; sleep 1; "
                             f"systemctl is-active --quiet {qu} || exit 2", timeout=60)
            if rc == 1:
                return f"{name}: راه‌اندازی Xray روی نود ناموفق بود — {(e or o).strip()[-250:]} (journalctl -u {unit} -e)"
            if rc == 2:
                return f"{name}: Xray روی نود بعد از اجرا متوقف شد (پورت {ib['port']} اشغال است؟) — journalctl -u {unit} -e"
            if rc:
                return f"{name}: وضعیت اجرای Xray روی نود تأیید نشد"
        return ""

    try:
        w = node_call(n, job)
    except Err as e:
        NODE_DIRTY.add(ib["id"])
        NODE_STATE[nid] = dict(NODE_STATE.get(nid) or {}, ok=False, ts=now(), err=str(e)[:200], up={})
        return f"{name}: {e} — بعد از وصل شدن نود دوباره اعمال می‌شود"
    NODE_DIRTY.discard(ib["id"])
    if w:
        return w
    st = NODE_STATE.setdefault(nid, dict(ok=True, ts=now(), err="", up={}, ver=n["xray_ver"] or ""))
    st.update(ok=True, ts=now(), err="")
    st.setdefault("up", {})[name] = True
    return ""


def vless_teardown_remote(ib):
    nid = ib_node(ib)
    n = q("SELECT * FROM nodes WHERE id=?", (nid,), True)
    if not n:
        return "نود موجود نیست"
    path, unit = xray_path(ib), xray_unit(ib)
    qu = shlex.quote(unit)
    script = (f"systemctl disable --now {qu} >/dev/null 2>&1; "
              f"if systemctl is-active --quiet {qu}; then exit 1; fi; "
              + node_fw_script(ib, False) +
              f"; rm -f {shlex.quote(path)} {shlex.quote(path[:-5] + '.new.json')} {shlex.quote(path[:-5] + '.add.json')}")
    try:
        rc, _, _ = node_call(n, lambda s: s.run(script, timeout=40))
        if rc:
            NODE_DIRTY.add(ib["id"])
            return "توقف سرویس روی نود تأیید نشد"
    except Err as e:
        log.warning("teardown %s روی نود: %s", ib["name"], e)
        NODE_DIRTY.add(ib["id"])
        return "ارتباط با نود برای توقف اینباند برقرار نشد"
    NODE_DIRTY.discard(ib["id"])
    ((NODE_STATE.get(nid) or {}).get("up") or {}).pop(ib["name"], None)


def node_probe(n):
    """یک اتصال SSH: نسخه‌ی Xray + وضعیت سرویس هر اینباند + آمار ترافیک؛ نتیجه در NODE_STATE"""
    nid, xb = n["id"], n["xray_bin"] or XRAY_BIN
    ibs = {r["name"]: r for r in q("SELECT * FROM inbounds WHERE node_id=? AND proto IN ('vless','ss','trojan') AND enabled=1", (nid,))}
    qx = shlex.quote(xb)
    parts = [f"echo '@@V'; {qx} version 2>/dev/null | head -1"]
    for ib in ibs.values():
        unit, path = shlex.quote(xray_unit(ib)), shlex.quote(xray_path(ib))
        parts.append(
            f"echo '@@I {ib['name']}'\n"
            f"if systemctl is-active --quiet {unit}; then echo 1; "
            f"P=$(grep -m1 -o '\"port\": *[0-9]*' {path} 2>/dev/null | grep -o '[0-9]*$'); "
            f"if [ -n \"$P\" ]; then {qx} api statsquery -s=127.0.0.1:$P -pattern 'user>>>' -reset=true 2>/dev/null || echo '{{}}'; "
            f"else echo '{{}}'; fi; echo '@@O'; "
            f"[ -n \"$P\" ] && {qx} api statsonlineiplist -s=127.0.0.1:$P -all 2>/dev/null || true; else echo 0; fi")
    rc, out, err = node_call(n, lambda s: s.run("\n".join(parts), timeout=45))
    if rc or "@@V" not in out:
        raise Err("پاسخ بررسی وضعیت نود ناقص است")
    chunks = out.split("@@I ")
    m = re.search(r"@@V\s*\n([^\n]*)", chunks[0])
    ver_line = m.group(1).strip() if m else ""
    mv = re.match(r"Xray\s+(\S+)", ver_line)
    ver = mv.group(1) if mv else (n["xray_ver"] or "")
    up = {}
    for ch in chunks[1:]:
        nm, _, body_ = ch.partition("\n")
        nm = nm.strip()
        flag, _, js = body_.partition("\n")
        up[nm] = flag.strip() == "1"
        js, _, onl = js.partition("@@O")
        if up[nm] and nm in ibs and onl.strip():
            try:
                NODE_ONLINE[ibs[nm]["id"]] = (time.time(), json.loads(onl).get("users") or [])
            except Exception:
                pass
        if up[nm] and nm in ibs and js.strip():
            _vless_ingest(ibs[nm], js)
    for nm in ibs:
        up.setdefault(nm, False)
    metrics = {}
    try:
        prev = (NODE_STATE.get(nid) or {}).get("ticks")
        metrics = node_call(n, lambda s: node_metrics(s, prev))
    except Err:
        pass
    NODE_STATE[nid] = dict(ok=True, ts=now(), err="", up=up, ver=ver, **metrics)
    _invalidate_probe()
    if ver and ver != (n["xray_ver"] or ""):
        x("UPDATE nodes SET xray_ver=? WHERE id=?", (ver, nid))


def node_cycle(n):
    try:
        node_probe(n)
    except Exception as e:
        st = NODE_STATE.get(n["id"]) or {}
        NODE_STATE[n["id"]] = dict(st, ok=False, ts=now(), err=str(e)[:200], up={})
        node_drop(n["id"])
        _invalidate_probe()
        return
    for r in q("SELECT id FROM inbounds WHERE node_id=?", (n["id"],)):
        if r["id"] in NODE_DIRTY:
            w = apply_inbound(r["id"])
            if w:
                log.warning(w)


def start_node_check(n):
    nid = n["id"]
    with _NODE_G:
        if nid in _NODE_CHECKS:
            web_count("node_skips")
            return
        _NODE_CHECKS.add(nid)

    def run_check():
        try:
            node_cycle(n)
        except Exception:
            log.exception("node cycle %s", nid)
        finally:
            with _NODE_G:
                _NODE_CHECKS.discard(nid)
    try:
        threading.Thread(target=run_check, daemon=True).start()
    except Exception:
        with _NODE_G:
            _NODE_CHECKS.discard(nid)
        raise


def node_loop():
    time.sleep(3)
    for r in q("SELECT id FROM inbounds WHERE COALESCE(node_id,0)>0"):
        NODE_DIRTY.add(r["id"])
    while True:
        try:
            for n in q("SELECT * FROM nodes"):
                start_node_check(n)
        except Exception:
            log.exception("nodes")
        time.sleep(STATS_INTERVAL)


def online_ids(stamp=None, node=None):
    stamp = now() if stamp is None else stamp
    sql = """SELECT DISTINCT c.id FROM clients c JOIN client_inbound b ON b.client_id=c.id
        JOIN inbounds i ON i.id=b.inbound_id
        LEFT JOIN admins a ON a.id=c.owner_id LEFT JOIN api_keys k ON k.id=c.key_id
        WHERE i.enabled=1 AND c.enabled=1 AND b.last_hs>:start AND b.last_hs<=:end
        AND (c.expiry=0 OR c.expiry>:end) AND (c.limit_bytes=0 OR c.limit_bytes>c.up_bytes+c.down_bytes)
        AND (a.id IS NULL OR (a.enabled=1 AND (a.expiry=0 OR a.expiry>:end)
             AND (a.limit_bytes=0 OR a.used_bytes<a.limit_bytes)))
        AND (k.id IS NULL OR ((k.expiry=0 OR k.expiry>:end) AND (k.limit_bytes=0 OR k.used_bytes<k.limit_bytes)))
        AND (:node IS NULL OR i.node_id=:node)"""
    return {r[0] for r in q(sql, {"start":stamp-180,"end":stamp,"node":node})}


def ser_node(n):
    st = NODE_STATE.get(n["id"]) or {}
    ni = q("SELECT COUNT(*) c FROM inbounds WHERE node_id=?", (n["id"],), True)["c"]
    nc = q("""SELECT COUNT(DISTINCT ci.client_id) c FROM client_inbound ci JOIN inbounds i ON i.id=ci.inbound_id
              WHERE i.node_id=?""", (n["id"],), True)["c"]
    online_count = len(online_ids(node=n["id"]))
    live = st.get("ok") and now()-st.get("ts", 0) < 120
    return dict(id=n["id"], name=n["name"], address=n["address"], ssh_port=n["ssh_port"], ssh_user=n["ssh_user"],
                country=n["country"], online_count=online_count, cpu=st.get("cpu") if live else None,
                ram=st.get("ram") if live else None, latency=st.get("latency") if live else None,
                note=n["note"], xray_ver=n["xray_ver"], created=n["created"], inbounds=ni, clients=nc,
                online=bool(live), checked=st.get("ts", 0), error=st.get("err", ""))


def node_unkey_script():
    b = shlex.quote(node_pub().split()[1])
    return (f"[ -f ~/.ssh/authorized_keys ] && {{ grep -vF {b} ~/.ssh/authorized_keys > ~/.ssh/authorized_keys.tmp; "
            f"cat ~/.ssh/authorized_keys.tmp > ~/.ssh/authorized_keys; rm -f ~/.ssh/authorized_keys.tmp; }}; true")


def node_parse(d, cur=None):
    nid = cur["id"] if cur else 0
    name = oneline(d.get("name"))[:40]
    if not name:
        raise Err("نام نود را وارد کنید")
    if q("SELECT 1 FROM nodes WHERE LOWER(name)=LOWER(?) AND id!=?", (name, nid), True):
        raise Err("این نام برای نود دیگری استفاده شده")
    addr = str(d.get("address") or "").strip()
    if not re.fullmatch(r"[A-Za-z0-9.\-:]{3,253}", addr):
        raise Err("آی‌پی یا دامنه‌ی نود نامعتبر است")
    port = num(d.get("ssh_port"), 22, 1, 65535, "پورت SSH")
    if q("SELECT 1 FROM nodes WHERE address=? AND ssh_port=? AND id!=?", (addr, port, nid), True):
        raise Err("این سرور قبلاً به‌عنوان نود اضافه شده")
    code = str(d.get("country", cur["country"] if cur else "") or "").strip().upper()
    if code and not re.fullmatch("[A-Z]{2}", code):
        raise Err("کد دوحرفی کشور را وارد کنید")
    return dict(name=name, address=addr, ssh_port=port, note=oneline(d.get("note"))[:100], country=code)


def node_job(j, d):
    """افزودن نود؛ در یک ترد جدا اجرا می‌شود و مراحل را در j['steps'] می‌نویسد."""
    steps = j["steps"]
    rs, key_added = None, False

    def step(t):
        s = {"t": t, "s": "run", "m": ""}
        steps.append(s)
        return s

    def ok(s, m=""):
        s["s"] = "ok"; s["m"] = m

    try:
        s = step("اتصال SSH با رمز")
        rs = _Remote(d["address"], d["ssh_port"], d["ssh_user"], d["ssh_pass"])
        rc, o, e = rs.run("id -u; uname -m; test -d /run/systemd/system && echo systemd || echo nosystemd; "
                          "cat /proc/sys/kernel/random/boot_id 2>/dev/null || echo none")
        f = o.split()
        if len(f) < 3 or f[0] != "0":
            raise Err("کاربر SSH باید root باشد")
        lb = (_read("/proc/sys/kernel/random/boot_id") or "").strip()
        if lb and len(f) > 3 and f[3] == lb:
            raise Err("این همان سروری است که پنل روی آن نصب است؛ خود پنل «نود اصلی» حساب می‌شود و لازم نیست اضافه شود")
        if f[2] != "systemd":
            raise Err("این سرور systemd ندارد؛ نود فقط روی لینوکس با systemd کار می‌کند")
        arch = f[1]
        ok(s, f"متصل شد ({arch})")

        s = step("نصب کلید پنل روی نود (رمز ذخیره نمی‌شود)")
        pub = node_pub()
        rc, o, e = rs.run("mkdir -p ~/.ssh && chmod 700 ~/.ssh && touch ~/.ssh/authorized_keys && chmod 600 ~/.ssh/authorized_keys && "
                          "{ [ ! -s ~/.ssh/authorized_keys ] || [ -z \"$(tail -c1 ~/.ssh/authorized_keys)\" ] || echo >> ~/.ssh/authorized_keys; } && "
                          f"{{ grep -qF {shlex.quote(pub.split()[1])} ~/.ssh/authorized_keys || echo {shlex.quote(pub)} >> ~/.ssh/authorized_keys; }}")
        if rc != 0:
            raise Err("نوشتن authorized_keys روی نود ناموفق بود: " + (o + e).strip()[:200])
        key_added = True
        rs.close(); rs = None
        try:
            rs = _Remote(d["address"], d["ssh_port"], d["ssh_user"], None, key=node_key())
        except Err:
            raise Err("ورود با کلید ممکن نشد؛ احتمالاً PubkeyAuthentication روی SSH نود غیرفعال است")
        ok(s, "ورود با کلید تأیید شد")

        s = step("بررسی و نصب Xray-core روی نود")
        rc, o, e = rs.run(XRAY_NODE_INSTALL, timeout=300)
        xb = "/usr/local/bin/xray"
        if rc == 4:               # نود به GitHub دسترسی ندارد → از روی پنل کپی می‌کنیم (اگر معماری یکی باشد)
            msg = ensure_xray()
            lb = xray_bin()
            if msg or not lb:
                raise Err("دانلود Xray روی نود ناموفق بود و روی پنل هم نشد: " + (msg or ""))
            norm = lambda a: {"x86_64": "x64", "amd64": "x64", "aarch64": "arm64", "arm64": "arm64"}.get(a.strip().lower(), a.strip().lower())
            if norm(platform.machine()) != norm(arch):
                raise Err(f"نود به GitHub دسترسی ندارد و معماری پنل ({platform.machine()}) با نود ({arch}) فرق دارد")
            with open(lb, "rb") as fh:
                rs.put(xb, fh.read(), 0o755)
            ok(s, "از روی پنل کپی شد (نود به GitHub دسترسی نداشت)")
        elif rc != 0:
            raise Err("نصب Xray ناموفق بود: " + (o + e).strip()[-250:])
        else:
            mb = re.search(r"^BIN=(\S+)$", o, re.M)
            xb = mb.group(1) if mb else xb
            vl = [ln for ln in o.splitlines() if ln and not ln.startswith("BIN=")]
            ok(s, vl[-1] if vl else "نصب شد")
        rc, o, e = rs.run(f"{shlex.quote(xb)} version | head -1")
        mv = re.match(r"Xray\s+(\S+)", o.strip())
        if rc != 0 or not mv:
            raise Err("Xray روی نود اجرا نمی‌شود: " + (o + e).strip()[:200])
        ver = mv.group(1)

        s = step("ساخت سرویس systemd و پوشه‌ی کانفیگ")
        rs.run(f"mkdir -p {shlex.quote(XRAY_DIR)}")
        rs.put(XRAY_UNIT, xray_unit_text(xb), 0o644)
        rc, o, e = rs.run("systemctl daemon-reload")
        if rc != 0:
            raise Err("systemctl daemon-reload ناموفق بود: " + (o + e).strip()[:200])
        ok(s)

        s = step("ثبت نود در پنل")
        nid = x("INSERT INTO nodes(name,address,ssh_port,ssh_user,xray_bin,xray_ver,note,created,country) VALUES(?,?,?,?,?,?,?,?,?)",
                (d["name"], d["address"], d["ssh_port"], d["ssh_user"], xb, ver, d["note"], now(), d["country"]))
        NODE_STATE[nid] = dict(ok=True, ts=now(), err="", up={}, ver=ver)
        ok(s, "نود آماده است؛ حالا می‌توانید روی آن اینباند VLESS بسازید")
        key_added = False
        j["state"] = "done"
    except Exception as e:
        log.warning("node_job: %s", e)
        for s_ in steps:
            if s_["s"] == "run":
                s_["s"] = "err"; s_["m"] = str(e)
        if not steps or steps[-1]["s"] != "err":
            steps.append({"t": "خطا", "s": "err", "m": str(e)})
        if key_added and rs:
            try:
                rs.run(node_unkey_script())
            except Exception:
                pass
        j["state"] = "failed"
    finally:
        if rs:
            rs.close()


@app.post("/api/nodes")
@auth
def node_create():
    d = body()
    v = node_parse(d)
    user = str(d.get("ssh_user") or "root").strip()
    if not re.fullmatch(r"[A-Za-z0-9_.\-]{1,32}", user):
        raise Err("نام کاربری SSH نامعتبر است")
    pw = str(d.get("ssh_pass") or "")
    if not pw:
        raise Err("رمز SSH نود را وارد کنید")
    for j in NODE_JOBS.values():
        if j["state"] == "run":
            raise Err("یک نود دیگر در حال اضافه شدن است؛ صبر کنید")
    jid = secrets.token_hex(6)
    j = {"state": "run", "steps": [], "name": v["name"]}
    NODE_JOBS[jid] = j
    while len(NODE_JOBS) > 20:
        NODE_JOBS.popitem(last=False)
    threading.Thread(target=node_job, args=(j, dict(v, ssh_user=user, ssh_pass=pw)), daemon=True).start()
    return jsonify(ok=True, job=jid)


@app.get("/api/nodes/job/<jid>")
@auth
def node_job_state(jid):
    j = NODE_JOBS.get(jid)
    if not j:
        raise Err("کار پیدا نشد")
    return jsonify(state=j["state"], steps=j["steps"], name=j["name"])


@app.put("/api/nodes/<int:nid>")
@auth
def node_update(nid):
    cur = q("SELECT * FROM nodes WHERE id=?", (nid,), True) or abort(404)
    v = node_parse(body(), cur)
    x("UPDATE nodes SET name=?, address=?, ssh_port=?, note=?, country=? WHERE id=?", (v["name"], v["address"], v["ssh_port"], v["note"], v["country"], nid))
    if (v["address"], v["ssh_port"]) != (cur["address"], cur["ssh_port"]):
        node_drop(nid)
    return jsonify(ok=True)


@app.post("/api/nodes/<int:nid>/check")
@auth
def node_check(nid):
    n = q("SELECT * FROM nodes WHERE id=?", (nid,), True) or abort(404)
    with _NODE_G:
        if nid in _NODE_CHECKS:
            return jsonify(error="بررسی این نود در حال انجام است"), 409
        _NODE_CHECKS.add(nid)
    try:
        node_probe(n)
    except Err as e:
        NODE_STATE[nid] = dict(NODE_STATE.get(nid) or {}, ok=False, ts=now(), err=str(e)[:200], up={})
        raise
    finally:
        with _NODE_G:
            _NODE_CHECKS.discard(nid)
    return jsonify(ok=True, node=ser_node(q("SELECT * FROM nodes WHERE id=?", (nid,), True)))


_IB_WRITER = threading.RLock()


def _write_inbound(fn):
    @wraps(fn)
    def wrapped(*args, **kwargs):
        with _IB_WRITER:
            return fn(*args, **kwargs)
    return wrapped


@app.delete("/api/nodes/<int:nid>")
@auth
@_write_inbound
def node_delete(nid):
    n = q("SELECT * FROM nodes WHERE id=?", (nid,), True) or abort(404)
    tuns = [r["name"] for r in q("SELECT * FROM tunnels") if nid in tun_ends(r)]
    if tuns:
        raise Err(f"این نود در تانل {', '.join(tuns)} استفاده شده؛ اول آن را از بخش «تانل» حذف کنید")
    ibs = q("SELECT * FROM inbounds WHERE node_id=?", (nid,))
    _protect_inbounds(ib["id"] for ib in ibs)
    if ibs and request.args.get("force") != "1":
        raise Err(f"این نود {len(ibs)} اینباند دارد؛ با حذف نود، اینباندها و اتصال کلاینت‌ها به آن‌ها هم حذف می‌شود")
    for ib in ibs:
        vless_teardown_remote(ib)
        x("DELETE FROM inbounds WHERE id=?", (ib["id"],))
    warn = ""
    try:
        node_call(n, lambda s: s.run(f"rm -f {shlex.quote(XRAY_UNIT)}; rm -rf {shlex.quote(XRAY_DIR)}; systemctl daemon-reload; "
                                     + node_unkey_script(), timeout=40))
    except Err as e:
        warn = f"نود از پنل حذف شد ولی پاک‌سازی روی خود سرور انجام نشد ({e}). کلید «sepipanel» را از ~/.ssh/authorized_keys آن سرور دستی پاک کنید."
    node_drop(nid)
    NODE_STATE.pop(nid, None)
    BP_NODE_CACHE.pop(nid, None)
    x("DELETE FROM nodes WHERE id=?", (nid,))
    return jsonify(ok=True, warn=warn)


# ------------------------------ وضعیت سیستم (فقط مدیر اصلی) ------------------------------
PROC_START = time.time()
HIST = collections.deque(maxlen=180)      # ۱۸۰ نمونه × ۵ ثانیه = ۱۵ دقیقه اخیر
_PREV = {"cpu": None, "net": None}


def _rd(path):
    try:
        with open(path) as f:
            return f.read()
    except Exception:
        return ""


def _cpu_times():
    f = _rd("/proc/stat").split("\n", 1)[0].split()
    if len(f) < 5:
        return None
    v = [int(a) for a in f[1:9]]
    return sum(v), v[3] + (v[4] if len(v) > 4 else 0)


def _meminfo():
    d = {}
    for ln in _rd("/proc/meminfo").splitlines():
        k, _, v = ln.partition(":")
        try:
            d[k] = int(v.split()[0]) * 1024
        except Exception:
            pass
    return d


def _net_counters(excl):
    """(rx, tx) کارت‌های واقعی سرور و (rx, tx) اینترفیس‌های وایرگارد پنل"""
    rx = tx = wrx = wtx = 0
    for ln in _rd("/proc/net/dev").splitlines()[2:]:
        name, _, rest = ln.partition(":")
        f = rest.split()
        if len(f) < 9:
            continue
        name = name.strip()
        r, t = int(f[0]), int(f[8])
        if name in excl or name.startswith("ppp"):
            wrx += r; wtx += t
        elif name != "lo":
            rx += r; tx += t
    return rx, tx, wrx, wtx


def _sockets():
    c = lambda ps: sum(max(0, len(_rd(p).splitlines()) - 1) for p in ps)
    return c(("/proc/net/tcp", "/proc/net/tcp6")), c(("/proc/net/udp", "/proc/net/udp6"))



# ------------------------------ گزارش ترافیک و عملیات گروهی ------------------------------
ensure_cols("nodes", {"country": "TEXT DEFAULT ''"})
x("""CREATE TABLE IF NOT EXISTS traffic_samples (
    stamp INTEGER PRIMARY KEY, rx INTEGER NOT NULL, tx INTEGER NOT NULL,
    seconds REAL NOT NULL, users INTEGER, online INTEGER, soon INTEGER)""")
_TRAFFIC = [0, 0, 0.0]


def record_traffic(t, current, previous):
    # Persist at most once per minute. Ignore resets and gaps while the host was asleep.
    if not previous or not 0 < t - previous[0] <= 60:
        return
    for i in (0, 1):
        _TRAFFIC[i] += max(0, current[i] - previous[1][i])
    _TRAFFIC[2] += t - previous[0]
    if _TRAFFIC[2] < 60:
        return
    stamp = int(t)
    counts = q("""SELECT COUNT(*), ?,
        COUNT(CASE WHEN enabled=1 AND expiry>? AND expiry<=? THEN 1 END) FROM clients""",
        (len(online_ids(stamp)), stamp, stamp+259200), True)
    x("INSERT OR REPLACE INTO traffic_samples VALUES(?,?,?,?,?,?,?)", (stamp, *_TRAFFIC, *counts))
    _TRAFFIC[:] = [0, 0, 0.0]
    x("DELETE FROM traffic_samples WHERE stamp < ?", (stamp - 31*86400,))


@app.get("/api/dashboard")
@auth
def dashboard():
    days = request.args.get("days", "1")
    if days not in ("1", "7", "30"):
        raise Err("بازه نامعتبر است")
    step = {"1": 1800, "7": 10800, "30": 43200}[days]
    end = now()
    start = end - int(days) * 86400
    data = q("""SELECT (stamp-?-1)/? AS bucket, SUM(rx) AS rx, SUM(tx) AS tx,
        SUM(seconds) AS seconds, AVG(users) AS users, AVG(online) AS online, AVG(soon) AS soon
        FROM traffic_samples WHERE stamp>? AND stamp<=? GROUP BY bucket ORDER BY bucket""",
        (start, step, start, end))
    totals = q("""SELECT COALESCE(SUM(rx+tx),0) AS bytes FROM traffic_samples
        WHERE stamp>=strftime('%s','now','localtime','start of day','utc')""", one=True)
    disk = shutil.disk_usage("/")
    return jsonify(start=start, step=step, count=int(days)*86400//step, samples=[dict(r) for r in data],
                   today=totals["bytes"], live=HIST[-1] if HIST else None,
                   disk=round(disk.used*100/max(1, disk.total), 1), uptime=int(time.time()-PROC_START),
                   health=health_snapshot())


# A group defines the desired links. client_inbound remains the source of
# protocol credentials, addresses and accounting for the running services.
def group_list(management=False):
    with LOCK:
        groups = {r["id"]:dict(id=r["id"],name=r["name"],revision=r["revision"],
                               inbound_ids=[],active_ids=[],subscription_ids=[])
                  for r in q("SELECT * FROM client_groups ORDER BY id")}
        for r in q("""SELECT gi.group_id,i.id,i.enabled,i.exclude_sub FROM group_inbounds gi
                      JOIN inbounds i ON i.id=gi.inbound_id ORDER BY gi.group_id,i.id"""):
            item = groups[r["group_id"]]
            if management or r["enabled"]:
                item["inbound_ids"].append(r["id"])
            if r["enabled"]:
                item["active_ids"].append(r["id"])
                if not r["exclude_sub"]:
                    item["subscription_ids"].append(r["id"])
        if management:
            counts = dict(q("SELECT group_id,COUNT(*) FROM clients WHERE group_id IS NOT NULL GROUP BY group_id"))
            for key, item in groups.items():
                item["client_count"] = counts.get(key,0)
    return list(groups.values())


def _group_ids(gid):
    return {r[0] for r in q("SELECT inbound_id FROM group_inbounds WHERE group_id=?",(gid,))}


def _group_members(gid):
    return [r[0] for r in q("SELECT id FROM clients WHERE group_id=? ORDER BY id",(gid,))]


def _group_id(value):
    if type(value) is not int or not 0 < value < 2**63:
        raise Err("شناسهٔ گروه باید یک عدد صحیح مثبت باشد")
    return value


def _check_group_target(gid):
    _group_id(gid)
    with LOCK:
        if not q("SELECT id FROM client_groups WHERE id=?",(gid,),True):
            raise Err("گروه انتخاب‌شده وجود ندارد")
        ids = _group_ids(gid)
        if not q("""SELECT 1 FROM group_inbounds g JOIN inbounds i ON i.id=g.inbound_id
                    WHERE g.group_id=? AND i.enabled=1 AND i.exclude_sub=0""",(gid,),True):
            raise Err("گروه باید حداقل یک اینباند فعال و قابل نمایش در ساب داشته باشد")
        return ids


def _group_input(data, previous):
    name = data.get("name")
    if not isinstance(name,str) or not 1<=len(name.strip())<=64 or re.search(r"[\x00-\x1f\x7f]",name):
        raise Err("نام گروه باید بین ۱ تا ۶۴ کاراکتر باشد")
    values = data.get("inbound_ids")
    if not isinstance(values,list) or not values:
        raise Err("حداقل یک اینباند برای گروه انتخاب کنید")
    if any(type(iid) is not int or not 0<iid<2**63 for iid in values):
        raise Err("شناسهٔ اینباند معتبر نیست")
    ids = set(values)
    if len(values)!=len(ids):
        raise Err("اینباند تکراری در گروه مجاز نیست")
    found = {r["id"]:r for r in q("SELECT * FROM inbounds") if r["id"] in ids}
    if ids!=set(found) or any(mt_shared(ib) for ib in found.values()):
        raise Err("اینباند نامعتبر است یا پروکسی عمومی است")
    if any(not found[iid]["enabled"] for iid in ids-previous):
        raise Err("امکان افزودن اینباند غیرفعال وجود ندارد")
    if not any(r["enabled"] and not r["exclude_sub"] for r in found.values()):
        raise Err("حداقل یک اینباند فعال و قابل نمایش در ساب انتخاب کنید")
    return name.strip(), ids


def _protect_inbounds(ids):
    for iid in ids:
        row = q("""SELECT g.name FROM client_groups g JOIN group_inbounds gi ON g.id=gi.group_id
                   WHERE gi.inbound_id=? LIMIT 1""",(iid,),True)
        if row:
            raise Err(f"ابتدا اینباند را از گروه «{row['name']}» خارج کنید")


def _prepare_members(ids, target):
    """Sign missing certificates outside SQLite. Recheck the snapshot before writing."""
    current = {cid:client_inbounds(cid) for cid in ids}
    certs = {}
    if target is not None:
        for iid in sorted(target):
            ib = q("SELECT * FROM inbounds WHERE id=?",(iid,),True)
            if not ib or mt_shared(ib):
                raise Err("یک اینباند گروه دیگر قابل استفاده نیست")
            if is_ovpn(ib):
                for cid in ids:
                    if iid not in current[cid]:
                        certs[cid,iid] = _issue_cert(ib)
    return current,certs


def _set_members(gid, target, prepared):
    """Inside transaction(). Never rebuild links that the old and new sets share."""
    current, certs = prepared
    affected = set()
    added = set()
    rows = {r["id"]:r for r in q("SELECT * FROM inbounds") if target and r["id"] in target}
    free4 = {}
    for cid, old in current.items():
        if client_inbounds(cid)!=old:
            raise Err("اتصال‌های کاربر تغییر کرده‌اند. صفحه را تازه کنید")
        if target is not None:
            for iid in sorted(target-old):
                ib = rows[iid]
                if ib["proto"]=="wg":
                    # Allocate in one pass for the entire cohort, inside the write transaction.
                    if iid not in free4:
                        net=ipaddress.ip_interface(ib["address4"])
                        used={r[0] for r in q("SELECT ip4 FROM client_inbound WHERE inbound_id=?",(iid,))}
                        free4[iid]=_free_addresses(net.network,used,str(net.ip))
                    x("INSERT INTO client_inbound(client_id,inbound_id,ip4) VALUES(?,?,?)",
                      (cid,iid,next(free4[iid])))
                else:
                    add_or_update_link(cid,ib,{},sync=False)
                if is_ovpn(ib):
                    _store_cert(cid,ib,certs.get((cid,iid)))
                else:
                    added.add(iid)
            for iid in old-target:
                x("DELETE FROM client_inbound WHERE client_id=? AND inbound_id=?",(cid,iid))
            affected.update(old ^ target)
        x("UPDATE clients SET group_id=? WHERE id=?",(gid,cid))
    for iid in sorted(added):
        sync_inbound_clients(iid)
    return affected


def _move_plan(ids, gid):
    require_active_admin()
    previous = {cid:owned(cid)["group_id"] for cid in ids}
    target = _check_group_target(gid) if gid is not None else None
    return previous,target,_prepare_members(ids,target)


def _move_apply(gid, plan):
    previous,target,prepared = plan
    require_active_admin()
    if any(owned(cid)["group_id"]!=old for cid,old in previous.items()):
        raise Err("عضویت کاربر تغییر کرده است. فهرست را تازه کنید")
    if gid is not None and _check_group_target(gid)!=target:
        raise Err("گروه تغییر کرده است. دوباره تلاش کنید")
    return _set_members(gid,target,prepared)


@app.get("/api/v1/groups")
@auth_any
def v1_groups():
    return jsonify(groups=group_list())


@app.get("/api/groups")
@auth
def groups_get():
    return jsonify(groups=group_list(True))


@app.post("/api/groups")
@app.put("/api/groups/<int:gid>")
@auth
@_write_inbound
def group_save(gid=None):
    data = body()
    existing = gid is not None
    old = q("SELECT * FROM client_groups WHERE id=?",(gid,),True) if existing else None
    if existing and not old:
        abort(404)
    previous = _group_ids(gid) if existing else set()
    name, target = _group_input(data,previous)
    members = _group_members(gid) if existing else []
    if existing and (data.get("revision",old["revision"])!=old["revision"] or
                     data.get("client_count",len(members))!=len(members)):
        return jsonify(error="گروه یا تعداد اعضا تغییر کرده است. صفحه را تازه کنید"),409
    prepared = _prepare_members(members,target) if previous!=target and members else None
    affected = set()
    with transaction():
        if existing and (_group_members(gid)!=members or
                         q("SELECT * FROM client_groups WHERE id=?",(gid,),True)!=old):
            raise Err("گروه حین ویرایش تغییر کرده است. دوباره تلاش کنید")
        if q("SELECT 1 FROM client_groups WHERE name=? AND id!=?",(name,gid or 0),True):
            raise Err("این نام گروه از قبل وجود دارد")
        if existing:
            x("UPDATE client_groups SET name=?,revision=revision+1 WHERE id=?",(name,gid))
        else:
            gid = x("INSERT INTO client_groups(name) VALUES(?)",(name,))
        if previous!=target:
            x("DELETE FROM group_inbounds WHERE group_id=?",(gid,))
            _db.executemany("INSERT INTO group_inbounds(group_id,inbound_id) VALUES(?,?)",
                            [(gid,iid) for iid in sorted(target)])
            if prepared:
                affected = _set_members(gid,target,prepared)
    return jsonify(ok=True,id=gid,count=len(members),warn=apply_many(affected)), (200 if existing else 201)


@app.delete("/api/groups/<int:gid>")
@auth
@_write_inbound
def group_delete(gid):
    with transaction():
        if not q("SELECT 1 FROM client_groups WHERE id=?",(gid,),True):
            abort(404)
        if q("SELECT 1 FROM clients WHERE group_id=? LIMIT 1",(gid,),True):
            raise Err("این گروه عضو دارد. ابتدا کاربران را منتقل یا از گروه خارج کنید")
        x("DELETE FROM client_groups WHERE id=?",(gid,))
    return jsonify(ok=True)


@app.put("/api/v1/clients/<int:cid>/group")
@auth_any
def client_group_update(cid):
    data=body()
    if set(data)!={"group_id"}:
        raise Err("فقط group_id را ارسال کنید")
    gid=data["group_id"]
    plan=_move_plan([cid],gid)
    with transaction():
        touched=_move_apply(gid,plan)
    return jsonify(ok=True,warn=apply_many(touched),client=_v1_client(cid))



def _bulk_inbounds(rows, targets, attach):
    if (not isinstance(targets, list) or not 1 <= len(targets) <= 32
            or any(type(i) is not int or not 0 < i < 2**63 for i in targets)
            or len(set(targets)) != len(targets) or len(rows) * len(targets) > 500):
        raise Err("۱ تا ۳۲ اینباند و حداکثر ۵۰۰ اتصال در هر عملیات انتخاب کنید")
    inbounds = [q("SELECT * FROM inbounds WHERE id=?", (iid,), True) for iid in targets]
    if any(not ib or (attach and not ib["enabled"]) for ib in inbounds):
        raise Err("اینباند وجود ندارد یا برای اتصال فعال نیست")
    return inbounds


def _prepare_bulk_certs(ids, targets):
    """OpenSSL may take seconds. Do not hold the panel's SQLite lock while signing."""
    result = {}
    for ib in _bulk_inbounds(ids, targets, True):
        if not is_ovpn(ib):
            continue
        iid = ib["id"]
        existing = {r[0] for r in q("SELECT client_id FROM client_inbound WHERE inbound_id=?", (iid,))}
        for cid in ids:
            if cid not in existing:
                owned(cid)
                result[iid, cid] = _issue_cert(ib)
    return result


def _bulk_links(rows, targets, attach, certs):
    """Recheck all membership and issuer data inside the bulk transaction."""
    if any(row["group_id"] is not None for row in rows):
        raise Err("برای کاربر عضو گروه، خود گروه را تغییر دهید یا ابتدا کاربر را از گروه خارج کنید")
    inbounds = _bulk_inbounds(rows, targets, attach)
    current = {r["id"]: client_inbounds(r["id"]) for r in rows}
    if not attach:
        enabled = {r[0] for r in q("SELECT id FROM inbounds WHERE enabled=1")}
        for links in current.values():
            if links.intersection(targets) and not (links.difference(targets) & enabled):
                raise Err("حداقل یک اینباند فعال برای هر کاربر باقی بگذارید")
    affected = set()
    for ib in inbounds:
        iid = ib["id"]
        changed = [cid for cid, links in current.items() if (iid in links) != attach]
        if not changed:
            continue
        if attach and is_ovpn(ib):
            for cid in changed:
                add_or_update_link(cid, ib, {}, sync=False)
                _store_cert(cid, ib, certs.get((iid, cid)))
        elif attach:
            for cid in changed:
                add_or_update_link(cid, ib, {}, sync=False)
            sync_inbound_clients(iid)
        else:
            _db.executemany("DELETE FROM client_inbound WHERE client_id=? AND inbound_id=?",
                            [(cid, iid) for cid in changed])
        affected.add(iid)
    return affected


@app.post("/api/clients/bulk")
@auth_adm
def client_bulk():
    data = body()
    if not isinstance(data, dict):
        raise Err("درخواست نامعتبر است")
    ids, action = data.get("ids"), data.get("action")
    if (not isinstance(ids, list) or not 1 <= len(ids) <= 100
            or any(type(i) is not int or not 0 < i < 2**63 for i in ids) or len(set(ids)) != len(ids)):
        raise Err("بین ۱ تا ۱۰۰ کاربر متفاوت انتخاب کنید")
    if action in ("group","ungroup"):
        if action=="group" and data.get("group_id") is None:
            raise Err("یک گروه انتخاب کنید")
        gid=data["group_id"] if action=="group" else None
        plan=_move_plan(ids,gid)
        with transaction():
            affected=_move_apply(gid,plan)
        return jsonify(ok=True,count=len(ids),warn=apply_many(affected))
    linking = action in ("attach", "detach")
    if linking and g.role != "super":
        return jsonify(error="مدیریت گروهی اتصال‌ها فقط برای مدیر اصلی در دسترس است"), 403
    if not linking and action not in ("renew", "add", "set", "enable", "disable"):
        raise Err("عملیات نامعتبر است")
    amount = str(data.get("amount", "")).strip()
    if action == "renew" and (not re.fullmatch(r"[0-9]{1,5}", amount) or not 1 <= int(amount) <= 36500):
        raise Err("تعداد روز باید بین ۱ و ۳۶۵۰۰ باشد")
    if action in ("add", "set"):
        if not re.fullmatch(r"[0-9]{1,7}(?:\.[0-9]{1,3})?", amount) or float(amount) <= 0:
            raise Err("حجم مثبت را به گیگابایت وارد کنید")
        size = _gb_bytes(amount)
    targets = data.get("inbound_ids")
    certs = _prepare_bulk_certs(ids, targets) if action == "attach" else {}
    affected = set()
    with LOCK:
        _db.execute("BEGIN IMMEDIATE")
        try:
            if action != "disable":
                require_active_admin()
            rows = [owned(cid) for cid in ids]
            if linking:
                affected = _bulk_links(rows, targets, action == "attach", certs)
            else:
                for c in rows:
                    cid = c["id"]
                    if action == "renew":
                        if not c["expiry"]:
                            raise Err("کاربر بدون تاریخ انقضا را از انتخاب خارج کنید")
                        x("UPDATE clients SET expiry=? WHERE id=?", (max(now(), c["expiry"])+86400*int(amount), cid))
                    elif action in ("add", "set"):
                        if action == "add" and not c["limit_bytes"]:
                            raise Err("اشتراک نامحدود نیازی به افزایش حجم ندارد")
                        cap = size if action == "set" else size+c["limit_bytes"]
                        if cap >= 2**63 or cap <= c["up_bytes"]+c["down_bytes"]:
                            raise Err("سقف جدید باید از میزان مصرف تک‌تک کاربران بیشتر باشد")
                        x("UPDATE clients SET limit_bytes=? WHERE id=?", (cap, cid))
                    elif action == "disable":
                        x("UPDATE clients SET enabled=0,reason='disabled' WHERE id=?", (cid,))
                    elif usage_state(c) != "active":
                        raise Err("ابتدا حجم یا اعتبار اشتراک‌های تمام‌شده را تمدید کنید")
                    if action == "enable" or (action != "disable" and c["reason"] in ("limit", "expired")
                                              and usage_state(owned(cid)) == "active"):
                        x("UPDATE clients SET enabled=1,reason='' WHERE id=?", (cid,))
                    # Pure quota/date changes do not require rewriting an active interface.
                    updated = owned(cid)
                    if updated["enabled"] != c["enabled"] or usage_state(updated) != usage_state(c):
                        affected.update(client_inbounds(cid))
            _db.commit()
        except BaseException:
            _db.rollback()
            raise
    warnings = []
    for iid in sorted(affected):
        try:
            if apply_inbound(iid):
                warnings.append(str(iid))
        except Exception:
            log.exception("bulk sync failed for inbound %s", iid)
            warnings.append(str(iid))
    warning = ("تغییرات ذخیره شد، اما اینباندهای زیر نیاز به همگام‌سازی دارند: " +
               ", ".join(warnings)) if warnings else ""
    return jsonify(ok=True, count=len(ids), warn=warning)


# ------------------------------ بکاپ زمان‌بندی‌شده ------------------------------
BACKUP_DIR = "/root/sepipanel-backups"
BACKUP_LOCK = threading.Lock()


def backup_config():
    return dict(mode=setting("backup_mode", "off"), hour=setting("backup_hour", "03:00"),
                keep=int(setting("backup_keep", "7")), last=int(setting("backup_last", "0")),
                error=setting("backup_error"), running=BACKUP_LOCK.locked(),
                server_time=time.strftime("%H:%M"))


@app.put("/api/backup/schedule")
@auth
def backup_schedule():
    d = body()
    if not isinstance(d, dict):
        raise Err("درخواست نامعتبر است")
    mode, hour, keep = d.get("mode"), str(d.get("hour")), str(d.get("keep"))
    if (mode not in ("off", "daily", "weekly") or not re.fullmatch(r"(?:[01]\d|2[0-3]):[0-5]\d", hour)
            or not re.fullmatch(r"(?:[1-9]|[12][0-9]|30)", keep)):
        raise Err("زمان یا تعداد بکاپ‌ها نامعتبر است")
    with LOCK:
        for k, v in (("backup_hour", hour), ("backup_keep", keep), ("backup_mode", mode)):
            set_setting(k, v)
    return jsonify(ok=True)


def scheduled_backup(keep):
    from contextlib import closing
    os.makedirs(BACKUP_DIR, mode=0o700, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=".pending-", dir=BACKUP_DIR)
    os.close(fd)
    deadline = time.monotonic()+120

    def progress(status, left, total):
        if time.monotonic() > deadline:
            raise TimeoutError("backup timeout")

    try:
        with closing(sqlite3.connect(DB_PATH, timeout=5)) as src, closing(sqlite3.connect(tmp)) as dst:
            src.backup(dst, pages=256, progress=progress)
            if dst.execute("PRAGMA quick_check").fetchall() != [("ok",)]:
                raise RuntimeError("backup integrity check")
        name = time.strftime("sepipanel-auto-%Y%m%d-%H%M%S-") + f"{time.time_ns()%10**9:09d}" + ".db"
        os.replace(tmp, os.path.join(BACKUP_DIR, name))
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)
    files = sorted(f for f in os.listdir(BACKUP_DIR)
                   if re.fullmatch(r"sepipanel-auto-\d{8}-\d{6}-\d{9}\.db", f))
    for old in files[:-keep]:
        os.unlink(os.path.join(BACKUP_DIR, old))


def backup_due(cfg, stamp):
    import datetime as dt
    if cfg["mode"] == "off":
        return False
    local = dt.datetime.fromtimestamp(stamp)
    if local.strftime("%H:%M") < cfg["hour"]:
        return False
    last = dt.datetime.fromtimestamp(cfg["last"])
    return (local.date()-last.date()).days >= (7 if cfg["mode"] == "weekly" else 1)


def backup_loop():
    while True:
        try:
            with LOCK:
                cfg = backup_config()
            if backup_due(cfg, now()):
                with BACKUP_LOCK:
                    scheduled_backup(cfg["keep"])
                    set_setting("backup_last", now())
                    set_setting("backup_error", "")
        except Exception as e:
            log.exception("scheduled backup")
            event("panel",0,"backup","error",True)
            try:
                set_setting("backup_error", type(e).__name__)
            except Exception:
                log.exception("backup error status")
            time.sleep(870)
        time.sleep(30)


def node_metrics(session, prev):
    # One short, read-only command over the existing SSH session, separate from Xray stats.
    started = time.monotonic()
    rc, out, _ = session.run("head -1 /proc/stat; grep -E '^(MemTotal|MemAvailable):' /proc/meminfo", timeout=8)
    metrics = dict(latency=round((time.monotonic()-started)*1000), cpu=None, ram=None)
    if rc:
        return metrics
    try:
        values = [int(s) for s in out.splitlines()[0].split()[1:9]]
        total, idle = sum(values), sum(values[3:5])
        metrics["ticks"] = (total, idle)
        if prev and total > prev[0] and idle >= prev[1]:
            metrics["cpu"] = round(100*max(0, 1-(idle-prev[1])/(total-prev[0])))
        mem = dict(re.findall(r"(MemTotal|MemAvailable):\s+(\d+)", out))
        metrics["ram"] = round(100*(1-int(mem["MemAvailable"])/int(mem["MemTotal"])))
    except (KeyError, ValueError, IndexError, ZeroDivisionError):
        pass
    return metrics



def sample():
    t = time.time()
    cur, prev, cpu = _cpu_times(), _PREV["cpu"], 0.0
    if cur and prev and cur[0] > prev[0]:
        cpu = round(max(0.0, 100 * (1 - (cur[1] - prev[1]) / (cur[0] - prev[0]))), 1)
    _PREV["cpu"] = cur
    excl = {r["name"] for r in q("SELECT name FROM inbounds")}
    n, pn, rate = _net_counters(excl), _PREV["net"], (0, 0, 0, 0)
    if pn and t > pn[0]:
        rate = [max(0, a - b) / (t - pn[0]) for a, b in zip(n, pn[1])]
    _PREV["net"] = (t, n)
    record_traffic(t, n, pn)
    mi = _meminfo()
    tot = mi.get("MemTotal", 0)
    ram = round(100 * (tot - mi.get("MemAvailable", mi.get("MemFree", 0))) / tot, 1) if tot else 0
    tcp, udp = _sockets()
    HIST.append(dict(t=int(t), cpu=cpu, ram=ram, rx=rate[0], tx=rate[1], wrx=rate[2], wtx=rate[3], tcp=tcp, udp=udp))


def sys_loop():
    next_tls_check = 0
    while True:
        try:
            if time.monotonic() >= next_tls_check:
                next_tls_check = time.monotonic() + 30
                check_cert()
                _prune_attempts()
            sample()
        except Exception:
            log.exception("sysstat")
        time.sleep(5)


def _ips(excl):
    rc, o, _ = run(["ip", "-o", "addr", "show", "scope", "global"], timeout=5)
    out = []
    for ln in (o or "").splitlines():
        f = ln.split()
        if len(f) >= 4 and f[2] in ("inet", "inet6") and f[1] not in excl:
            out.append(dict(i=f[1], ip=f[3].split("/")[0]))
    return out


@app.get("/api/sys")
@auth
def sys_api():
    ibs = q("SELECT name FROM inbounds")
    excl = {r["name"] for r in ibs}
    ups = up_ifaces()
    mi, ci = _meminfo(), _rd("/proc/cpuinfo")
    mm = re.search(r"model name\s*:\s*(.+)", ci)
    mhz = [float(v) for v in re.findall(r"cpu MHz\s*:\s*([\d.]+)", ci)]
    try:
        du = shutil.disk_usage("/")
    except Exception:
        du = (0, 0, 0)
    st = _rd("/proc/self/status")
    rss, thr = re.search(r"VmRSS:\s*(\d+)", st), re.search(r"Threads:\s*(\d+)", st)
    try:
        la = list(os.getloadavg())
    except Exception:
        la = [0, 0, 0]
    up = _rd("/proc/uptime").split()
    rx, tx, wrx, wtx = _net_counters(excl)
    cs = q("SELECT COUNT(*) n, COALESCE(SUM(up_bytes+down_bytes),0) u FROM clients", (), True)
    on = len(online_ids())
    return jsonify(
        host=socket.gethostname(), kernel=platform.release(), cores=os.cpu_count() or 1,
        model=mm.group(1).strip() if mm else "", mhz=round(sum(mhz) / len(mhz)) if mhz else 0,
        mem=dict(total=mi.get("MemTotal", 0), avail=mi.get("MemAvailable", mi.get("MemFree", 0)),
                 swap_total=mi.get("SwapTotal", 0), swap_free=mi.get("SwapFree", 0)),
        disk=dict(total=du[0], used=du[1], free=du[2]), load=la, uptime=float(up[0]) if up else 0,
        panel_up=time.time() - PROC_START, health=health_snapshot(),
        panel=dict(rss=int(rss.group(1)) * 1024 if rss else 0, threads=int(thr.group(1)) if thr else 0),
        net=dict(rx=rx, tx=tx, wrx=wrx, wtx=wtx), ips=_ips(excl),
        wg=dict(up=len([r for r in ibs if r["name"] in ups]), total=len(ibs), clients=cs["n"], online=on, usage=cs["u"]),
        hist=list(HIST))


_PROBE_LOCK = threading.Lock()
_PROBE_CHANGE = threading.Lock()
_PROBE_EPOCH = 0


def _invalidate_probe():
    global _PROBE_STATE, _PROBE_EPOCH
    with _PROBE_CHANGE:
        _PROBE_EPOCH += 1
        _PROBE_STATE = (0.0, *_PROBE_STATE[1:])


_PROBE_STATE = (0.0, frozenset(), "", "", "")


def _refresh_ifaces():
    global _PROBE_STATE
    try:
        epoch = _PROBE_EPOCH
        ups = _read_up_ifaces()
        versions = []
        for tool in ("wg", "awg"):
            rc, out, _ = run([tool, "--version"], timeout=3)
            versions.append(out.strip() if rc == 0 else "")
        iface = detect_iface()
        with _PROBE_CHANGE:
            if epoch == _PROBE_EPOCH:
                _PROBE_STATE = (time.monotonic(), frozenset(ups), *versions, iface)
    except Exception:
        log.exception("interface status refresh failed")
    finally:
        _PROBE_LOCK.release()


# ---- Local monitoring. Events contain codes and numeric IDs only. ----
_EVENT_LABELS = {
    "down": "سرویس پاسخ نمی‌دهد", "up": "سرویس دوباره در دسترس است",
    "retry": "تلاش برای بازیابی", "failed": "بازیابی ناموفق بود",
    "rollback": "تنظیمات قبلی بازگردانی شد", "rollback_failed": "اجرای تنظیمات قبلی ناموفق بود",
    "partial": "عملیات به‌طور کامل اعمال نشد", "internal": "خطای داخلی در پنل",
    "sub_invalid": "یکی از کانفیگ‌های اشتراک قابل تولید نیست",
    "config": "بررسی کانفیگ ناموفق بود", "tls": "گواهی یا کلید HTTPS در دسترس نیست یا معتبر نیست",
    "monitor": "بررسی وضعیت با خطا مواجه شد", "backup": "بکاپ خودکار ناموفق بود",
    "sync": "همگام‌سازی سرویس ناموفق بود", "sync_ok": "همگام‌سازی انجام شد",
}
_CATEGORIES = dict(panel="پنل", node="نود", inbound="اینباند", api="API")
_NOTIFY_FILE = os.path.join(os.path.dirname(DB_PATH), ".alerts.json")
_EVENT_LOCK = threading.Lock()
_LAST_EVENT = {}


def _event_text(row):
    label = _CATEGORIES.get(row["category"], "پنل")
    return label + (f" #{row['subject']}" if row["subject"] else "") + " — " + _EVENT_LABELS.get(row["code"], "خطای سرویس")


def event(category, subject, code, severity="error", notify=False):
    try:
        with LOCK, _EVENT_LOCK:
            key = (category, int(subject), code)
            t = now()
            if t - _LAST_EVENT.get(key, 0) < 60:
                return
            if len(_LAST_EVENT) >= 1024:
                _LAST_EVENT.clear()
            pending = int(notify and os.path.isfile(_NOTIFY_FILE))
            x("INSERT INTO panel_events(ts,category,subject,code,severity,pending) VALUES(?,?,?,?,?,?)",
              (t, category, subject, code, severity, pending))
            x("DELETE FROM panel_events WHERE id <= (SELECT MAX(id) FROM panel_events)-300")
            _LAST_EVENT[key] = t
    except Exception:
        log.warning("event store unavailable")


def _notify_cfg():
    try:
        cfg = json.loads(_read(_NOTIFY_FILE) or "{}")
        if isinstance(cfg,dict) and cfg.get("token") and cfg.get("chat"):
            return cfg
    except (OSError, ValueError):
        pass
    return {}


def _send_telegram(cfg, message):
    # No redirects, no user-controlled host and no exception text containing the bot URL.
    conn = http.client.HTTPSConnection("api.telegram.org", timeout=6)
    try:
        payload = json.dumps({"chat_id":cfg["chat"], "text":"SepiPanel\n"+message}).encode()
        conn.request("POST", "/bot"+cfg["token"]+"/sendMessage", payload, {"Content-Type":"application/json"})
        res = conn.getresponse()
        return res.status == 200 and json.loads(res.read(65536)).get("ok") is True
    except Exception:
        return False
    finally:
        conn.close()


def _flush_alerts():
    cfg = _notify_cfg()
    if not cfg or now() < int(setting("alert_retry", "0")):
        return
    events = q("SELECT * FROM panel_events WHERE pending=1 AND ts>? ORDER BY id LIMIT 12", (now()-3600,))
    if not events:
        return
    message = "\n".join(_event_text(row) for row in events)
    if _send_telegram(cfg, message):
        x("UPDATE panel_events SET pending=0 WHERE id<=?", (events[-1]["id"],))
        set_setting("alert_retry",0)
        set_setting("alert_error",0)
    else:
        set_setting("alert_error",now())
        set_setting("alert_retry",now()+180)


def _monitor_settings():
    cfg = _notify_cfg()
    return dict(automatic=setting("auto_repair","1")=="1", telegram=bool(cfg),
                alert_error=int(setting("alert_error","0")), last_watch=int(setting("watch_seen","0")),
                last_monitor=MONITOR_SEEN, count=q("SELECT COUNT(*) FROM panel_events", (), True)[0])


@app.get("/api/monitor")
@auth
def monitor_status():
    entries = [dict(ts=r["ts"], severity=r["severity"], message=_event_text(r))
               for r in q("SELECT * FROM panel_events ORDER BY id DESC LIMIT 100")]
    return jsonify(settings=_monitor_settings(), events=entries)


@app.put("/api/monitor")
@auth
def monitor_save():
    data = body()
    if type(data.get("automatic")) is not bool or type(data.get("telegram")) is not bool:
        raise Err("وضعیت پایش و هشدار را مشخص کنید")
    old = _notify_cfg()
    if data["telegram"]:
        if (data.get("token") or data.get("chat")) and not request.is_secure and request.remote_addr not in ("127.0.0.1","::1"):
            raise Err("برای تنظیم ربات از HTTPS یا دسترسی محلی استفاده کنید")
        token = str(data.get("token") or "").strip()
        chat = str(data.get("chat") or "").strip()
        if token or chat or not old:
            if not re.fullmatch(r"[0-9]{5,16}:[a-zA-Z0-9_-]{20,100}", token) or not re.fullmatch(r"-?[1-9][0-9]{0,18}", chat):
                raise Err("توکن ربات و شناسهٔ عددی مقصد را با هم وارد کنید")
            folder = os.path.dirname(_NOTIFY_FILE)
            with tempfile.TemporaryDirectory(dir=folder) as tmp:
                path = os.path.join(tmp, "config")
                write_file(path, json.dumps(dict(token=token,chat=chat)), 0o600, backup=False)
                os.replace(path, _NOTIFY_FILE)
    elif os.path.exists(_NOTIFY_FILE):
        os.unlink(_NOTIFY_FILE)
    if old != _notify_cfg():
        x("UPDATE panel_events SET pending=0 WHERE pending=1")
        set_setting("alert_retry",0)
        set_setting("alert_error",0)
    set_setting("auto_repair",int(data["automatic"]))
    return jsonify(ok=True,settings=_monitor_settings())


@app.post("/api/monitor/test")
@auth
def test_notification():
    cfg = _notify_cfg()
    if not cfg:
        raise Err("ابتدا هشدار تلگرام را تنظیم کنید")
    if not _send_telegram(cfg, "پیام آزمایشی پایش پنل"):
        raise Err("ارسال انجام نشد. مقصد، شروع گفت‌وگو با ربات و دسترسی به تلگرام را بررسی کنید")
    set_setting("alert_retry",0)
    set_setting("alert_error",0)
    return jsonify(ok=True)


def _check_inbound(ib):
    """Inspect this managed service and its installed config. Do not start a client or dial an endpoint."""
    if not ib["enabled"]:
        raise Err("اینباند غیرفعال است")
    if ib_node(ib):
        node = q("SELECT * FROM nodes WHERE id=?", (ib_node(ib),), True)
        if not node:
            raise Err("نود در دسترس نیست")
        unit, cmd, path = (shlex.quote(val) for val in (xray_unit(ib),node["xray_bin"] or XRAY_BIN,xray_path(ib)))
        rc, _, _ = node_call(node,lambda session:session.run(
            f"systemctl is-active --quiet {unit} && {cmd} run -test -c {path} >/dev/null 2>&1",timeout=22))
        return [("سرویس و فایل Xray روی نود",rc==0)]
    checks = [("وضعیت سرویس",iface_up(ib))]
    if is_mt(ib):
        checks.append(("برابری تنظیمات با فایل نصب‌شده",_read(mt_path(ib))==mt_config(ib)))
        checks.append(("پاسخ آمار محلی MTProto",mt_status(ib)["ready"]))
    elif is_vless(ib):
        binary = xray_bin()
        checks.append(("اعتبار فایل فعال Xray", bool(binary and run([binary,"run","-test","-c",xray_path(ib)],timeout=20)[0]==0)))
    elif is_ovpn(ib):
        checks.append(("فایل سرور OpenVPN",bool(_read(ovpn_conf_path(ib)))))
        checks.append(("تازگی آمار OpenVPN",ovpn_status(ib) is not None))
    elif is_l2tp(ib):
        checks.append(("فایل‌های سرویس",all(_read(L2TP_FILES[k]) for k in ("xl2tpd","ppp","ipsec_conf"))))
    else:
        checks.append(("اعتبار فایل رابط", run([tools(ib)[1],"strip",conf_path(ib)], timeout=10)[0]==0))
        rc, out, _ = run([tools(ib)[0],"show",ib["name"],"listen-port"],timeout=6)
        checks.append(("پورت رابط",rc==0 and out.strip()==str(ib["port"])))
    if is_mt(ib) or is_vless(ib) or is_ovpn(ib) or is_l2tp(ib):
        for net in sorted(ib_nets(ib)):
            rc, out, _ = run(["ss", "-Hln"+("t" if net=="tcp" else "u"),"sport","=",":"+str(ib["port"])],timeout=5)
            checks.append((f"پورت {net.upper()} روی سرور",bool(out.strip()) if rc==0 else None))
    return checks


@app.post("/api/inbounds/<int:iid>/check")
@auth
def inbound_check(iid):
    ib = q("SELECT * FROM inbounds WHERE id=?", (iid,), True) or abort(404)
    try:
        checks = _check_inbound(ib)
    except Err:
        raise
    except Exception:
        event("inbound",iid,"config")
        raise Err("اجرای بررسی ناموفق بود")
    healthy = all(ok is True for _,ok in checks)
    if not healthy:
        event("inbound",iid,"config","warn")
    return jsonify(healthy=healthy, checks=[dict(label=k,ok=v) for k,v in checks])


MONITOR_SEEN = 0
_HEALTH_COUNTS = {}
_REPAIR_TIMES = {}


def _incident(kind, key, good):
    identity = (kind,key)
    previous = _HEALTH_COUNTS.get(identity,0)
    if good:
        if previous >= 2:
            event(kind,key,"up","info",True)
        _HEALTH_COUNTS.pop(identity,None)
        return 0
    count = previous+1
    _HEALTH_COUNTS[identity] = count
    if count==2:
        event(kind,key,"down","error",True)
    return count


def _can_repair(key, t):
    attempts = [when for when in _REPAIR_TIMES.get(key, []) if t-when < 3600]
    if len(attempts)>=3 or (attempts and t-attempts[-1]<300):
        return False
    _REPAIR_TIMES[key] = attempts+[t]
    return True


def _monitor_ready(ib):
    if not iface_up(ib):
        return False
    if not is_mt(ib):
        return True
    return mt_status(ib)["ready"] and _read(mt_path(ib))==mt_config(ib)


def monitor_cycle():
    global MONITOR_SEEN
    MONITOR_SEEN = now()
    for nid in [r[0] for r in q("SELECT id FROM nodes")]:
        st = NODE_STATE.get(nid, {})
        if st or now()-PROC_START>90:
            _incident("node",nid,st.get("ok") and now()-st.get("ts",0)<120)
    active = {r["id"]:r for r in q("SELECT * FROM inbounds WHERE enabled=1")}
    for iid, ib in active.items():
        if ib_node(ib):
            st = NODE_STATE.get(ib_node(ib), {})
            if not st.get("ok") or now()-st.get("ts",0)>=120:
                continue
        try:
            down = _incident("inbound",iid,_monitor_ready(ib))
            if down<2 or setting("auto_repair","1")!="1" or not APPLY_LOCK.acquire(False):
                continue
            try:
                current = q("SELECT * FROM inbounds WHERE id=?", (iid,), True)
                if current!=ib or not current["enabled"] or _monitor_ready(current):
                    continue
                if not _can_repair(("inbound",iid), time.monotonic()):
                    continue
                event("inbound",iid,"retry","warn")
                if apply_inbound(iid,restart=True):
                    event("inbound",iid,"failed","error",True)
            finally:
                APPLY_LOCK.release()
        except Exception:
            event("inbound",iid,"monitor","warn")
    for identity in list(_HEALTH_COUNTS):
        if identity[0]=="inbound" and identity[1] not in active:
            _HEALTH_COUNTS.pop(identity,None)


def monitor_loop():
    while True:
        time.sleep(30)
        try:
            monitor_cycle()
        except Exception:
            event("panel",0,"monitor","warn")


def _loopback_healthy():
    c = panel_cfg()
    # Only the fixed local probe, without tokens, cookies, proxy settings or redirects.
    runtime = json.loads(setting("watch_live","{}"))
    c["port"] = runtime.get("port",c["port"])
    if runtime.get("tls",bool(c["cert"] or c["key"])):
        context = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
        context.check_hostname = False
        context.verify_mode = ssl.CERT_NONE
        conn = http.client.HTTPSConnection("127.0.0.1", c["port"],timeout=5,context=context)
    else:
        conn = http.client.HTTPConnection("127.0.0.1", c["port"],timeout=5)
    try:
        conn.request("GET","/sub/diagnostic-no-user")
        response = conn.getresponse()
        return response.status==404 and response.getheader("X-Sepi-Probe")=="ok"
    except (OSError,http.client.HTTPException):
        return False
    finally:
        conn.close()


def watch_cycle():
    state = run(["systemctl","is-active","sepipanel.service"],timeout=5)[1].strip()
    set_setting("watch_seen",now())
    if state in ("active","failed"):
        count = _incident("panel",0,state=="active" and _loopback_healthy())
        if count>=3 and setting("auto_repair","1")=="1" and _can_repair(("panel",0),time.monotonic()):
            event("panel",0,"retry","warn")
            # try-restart respects a deliberate systemctl stop.
            action = "try-restart" if state=="active" else "restart"
            if run(["systemctl",action,"sepipanel.service"],timeout=45)[0]:
                event("panel",0,"failed","error",True)
    elif state=="inactive":
        _HEALTH_COUNTS.pop(("panel",0), None)
    _flush_alerts()


def watch_main():
    # Reopen SQLite after a restore instead of writing into the replaced file.
    inode = os.stat(DB_PATH).st_ino
    while True:
        time.sleep(20)
        if os.stat(DB_PATH).st_ino != inode:
            return
        try:
            watch_cycle()
        except Exception:
            log.warning("watchdog tick failed")



def up_ifaces():
    stamp = _PROBE_STATE[0]
    if (not stamp or time.monotonic() - stamp > 5) and _PROBE_LOCK.acquire(False):
        try:
            worker = threading.Thread(target=_refresh_ifaces, daemon=True)
            worker.start()
        except BaseException:
            _PROBE_LOCK.release()
            raise
        worker.join(timeout=0.35)
    return _PROBE_STATE[1] if _PROBE_STATE[0] and time.monotonic()-_PROBE_STATE[0] <= 90 else frozenset()


def _read_up_ifaces():
    ups = set()
    for t in ("wg", "awg"):
        rc, o, _ = run([t, "show", "interfaces"], timeout=10)
        if rc == 0:
            ups |= set(o.split())
    l = q("SELECT name FROM inbounds WHERE proto='l2tp' AND enabled=1")
    if l and l2tp_up():
        ups |= {r["name"] for r in l}
    for r in q("SELECT * FROM inbounds WHERE proto='mtproto' AND enabled=1"):
        if mt_up(r):
            ups.add(r["name"])
    for r in q("SELECT * FROM inbounds WHERE proto='ovpn' AND enabled=1"):
        if ovpn_up(r):
            ups.add(r["name"])
    for r in q("SELECT * FROM inbounds WHERE proto IN ('vless','ss','trojan') AND enabled=1"):
        if xray_up(r):
            ups.add(r["name"])
    return ups


def state_super():
    ups = up_ifaces()
    _, _, ver, aver, iface = _PROBE_STATE
    return jsonify(
        groups=group_list(True),
        inbounds=[ser_inbound(r, ups) for r in q("SELECT * FROM inbounds ORDER BY id")],
        clients=serialize_clients(q("SELECT * FROM clients ORDER BY id DESC")),
        settings=dict(public_url=setting("public_url"), sub_title=setting("sub_title", "WireGuard"), sub_telegram=setting("sub_telegram", ""),
                      sub_remark=setting("sub_remark", SUB_REMARK_DEFAULT),
                      update_interval=int(setting("update_interval", "12") or 12)),
        role="super", admins=[ser_admin(a) for a in q("SELECT * FROM admins ORDER BY id DESC")],
        nodes=[ser_node(n) for n in q("SELECT * FROM nodes ORDER BY id")],
        defaults=inbound_defaults(), panel=panel_info(), tor=tor_brief(), monitor=_monitor_settings(),
        probe_pending=not _PROBE_STATE[0] or time.monotonic()-_PROBE_STATE[0]>10,
        server=dict(wg=ver, awg=aver, nat_iface=iface, qr=bool(qrcode),
                    now=now(), base=base_url()))


def ser_admin(a):
    d = {k: a[k] for k in ("id", "username", "name", "note", "enabled", "limit_bytes", "used_bytes", "expiry",
                           "created", "last_login")}
    d["state"] = admin_state(a)
    cs = q("SELECT COUNT(*) n, COALESCE(SUM(up_bytes+down_bytes),0) u FROM clients WHERE owner_id=?", (a["id"],), True)
    if not hasattr(g, "_online_ids"):
        g._online_ids = online_ids()
    d["clients"], d["clients_used"] = cs["n"], cs["u"]
    d["online"] = sum(r[0] in g._online_ids for r in q("SELECT id FROM clients WHERE owner_id=?", (a["id"],)))


    return d


def state_admin():
    a = q("SELECT * FROM admins WHERE id=?", (g.aid,), True)
    ups = up_ifaces()
    ibs = [dict(id=r["id"], name=r["name"], remark=r["remark"], address4=r["address4"], awg=is_awg(r), enabled=1,
                up=r["name"] in ups, exclude_sub=r["exclude_sub"], proto=r["proto"] or "wg", psk=r["psk"] if is_l2tp(r) else "",
                endpoint=r["endpoint"])
           for r in q("SELECT * FROM inbounds WHERE enabled=1 ORDER BY id") if not mt_shared(r)]
    return jsonify(role="admin", groups=group_list(), inbounds=ibs, me=ser_admin(a), settings={}, admins=[],
                   clients=serialize_clients(q("SELECT * FROM clients WHERE owner_id=? ORDER BY id DESC", (g.aid,))),
                   panel=dict(user=a["username"]), server=dict(qr=bool(qrcode), now=now(), base=base_url()))


# ------------------------------ API تب Tor (فقط مدیر اصلی) ------------------------------
def _tor_cc(cc):
    cc = str(cc or "").lower()
    if not tor_cc_ok(cc):
        raise Err("کد کشور نامعتبر است")
    return cc


_ARVAN_WRITE = threading.Lock()
_ARVAN_PROBES = threading.BoundedSemaphore(4)


def _arvan_request(token, path, payload=None):
    # Fixed authority, no environment proxy, credentials on this request only. Never follow redirects.
    conn = http.client.HTTPSConnection("napi.arvancloud.ir", timeout=12)
    try:
        conn.request("POST" if payload else "GET", "/cdn/4.0/domains"+path,
                     body=json.dumps(payload) if payload else None,
                     headers={"Authorization": "Apikey "+token, "Accept": "application/json",
                              "Content-Type": "application/json"})
        res = conn.getresponse()
        if not 200 <= res.status < 300:
            raise Err("پاسخ API آروان: HTTP "+str(res.status)+"؛ دسترسی و تنظیمات را بررسی کنید")
        if payload:
            return {}
        data = json.loads(res.read(2**21))
        if not isinstance(data, dict) or not isinstance(data.get("data"), list):
            raise ValueError
        return data
    except (http.client.HTTPException, OSError, ValueError):
        raise Err("پاسخ معتبر از آروان دریافت نشد؛ قبل از تلاش دوباره وضعیت رکورد را بخوانید") from None
    finally:
        conn.close()


def _arvan_pages(token, path):
    rows = []
    for page in range(1, 21):
        data = _arvan_request(token, path+"?per_page=50&page="+str(page))
        rows.extend(item for item in data["data"] if isinstance(item, dict))
        meta = data.get("meta") or {}
        links = data.get("links") or {}
        if not isinstance(meta, dict) or not isinstance(links, dict):
            raise Err("پاسخ صفحه‌بندی آروان نامعتبر است")
        last = meta.get("last_page")
        if last is not None and str(last).isdigit():
            if page >= int(last):
                return rows
        elif not links.get("next") and ("next" in links or len(data["data"]) < 50):
            return rows
    raise Err("فهرست کامل دریافت نشد؛ تغییری اعمال نشد")


def _arvan_public(addr):
    try:
        ip = ipaddress.ip_address(addr)
        return ip.version == 4 and ip.is_global and not ip.is_multicast and not ip.is_reserved
    except ValueError:
        return False


def _arvan_records(token, zone):
    records = []
    for x_ in _arvan_pages(token, "/"+zone+"/dns-records"):
        kind = str(x_.get("type", "")).upper()
        name = str(x_.get("name", "")).lower().rstrip(".")
        full = zone if name in ("", "@", zone) else name if name.endswith("."+zone) else name+"."+zone
        values = x_.get("value", [])
        addresses = []
        if kind in ("A", "AAAA"):
            for v in values if isinstance(values, list) else [values]:
                addr = str(v.get("ip", "") if isinstance(v, dict) else v)
                try:
                    addresses.append(str(ipaddress.ip_address(addr)))
                except ValueError:
                    pass
        records.append(dict(name=full, type=kind, cloud=x_.get("cloud") in (True, 1, "1"),
                            addresses=addresses, ttl=str(x_.get("ttl", ""))[:10]))
    return records


@app.post("/api/arvan/dns")
@auth
def arvan_dns():
    if not request.is_secure and (request.remote_addr not in ("127.0.0.1", "::1")
                                  or urlsplit(request.host_url).hostname not in ("localhost", "127.0.0.1", "::1")):
        raise Err("برای ارسال کلید از HTTPS یا تونل localhost استفاده کنید")
    d = body()
    token = re.sub(r"(?i)^apikey +", "", str(d.get("key") or "").strip())
    if not re.fullmatch(r"[!-~]{8,512}", token):
        raise Err("کلید API معتبر وارد کنید")
    action = d.get("action")
    if action == "zones":
        return jsonify(zones=[str(r["domain"]) for r in _arvan_pages(token, "") if r.get("domain")])
    zone = arvan_domain(d.get("zone"))
    if action == "records":
        return jsonify(records=_arvan_records(token, zone))
    if action != "create":
        raise Err("عملیات نامعتبر")
    host = arvan_domain(d.get("host"))
    addr = str(d.get("ip", "")).strip()
    if not host.endswith("."+zone) or not _arvan_public(addr) or d.get("confirm") != host:
        raise Err("زیردامنه، تأیید نام و IPv4 عمومی مبدأ لازم است")
    with _ARVAN_WRITE:
        if any(row["name"] == host for row in _arvan_records(token, zone)):
            raise Err("این نام قبلاً رکورد دارد؛ تغییری اعمال نشد")
        _arvan_request(token, "/"+zone+"/dns-records", dict(type="A", name=host[:-len(zone)-1],
                       ttl=120, cloud=True, value=[{"ip": addr}]))
        try:
            verified = any(r["type"] == "A" and r["name"] == host and r["cloud"] and addr in r["addresses"]
                           for r in _arvan_records(token, zone))
        except Err:
            verified = False
        return jsonify(accepted=True, verified=verified)


def _arvan_probe(host, o):
    start = time.monotonic()
    report = dict(dns=False, tls=False, stage="DNS", transport=o["transport"])
    try:
        addresses = list(dict.fromkeys(r[4][0] for r in socket.getaddrinfo(host, 443, socket.AF_INET, socket.SOCK_STREAM)))
        if not addresses or not all(_arvan_public(a) for a in addresses):
            raise Err("فقط IPv4 عمومی قابل آزمایش است")
        report.update(dns=True, stage="TCP", ip=addresses[0])
        ctx = ssl.create_default_context()
        ctx.set_alpn_protocols(arvan_alpn(o["transport"]).split(","))
        # Connect only to the checked numeric address, keep the configured TLS name.
        with socket.create_connection((addresses[0], 443), timeout=5) as raw:
            report["stage"] = "TLS"
            with ctx.wrap_socket(raw, server_hostname=host) as sock:
                cert = sock.getpeercert()
                alpn = sock.selected_alpn_protocol() or ""
                report.update(tls=True, alpn=alpn, expires=cert.get("notAfter", ""), stage="edge")
                if o["transport"] != "ws":
                    if o["transport"] == "grpc" and alpn != "h2":
                        report["stage"] = "ALPN"
                    return report
                path = o["path"]
                if not re.fullmatch(r"/[A-Za-z0-9._~/-]*", path):
                    raise Err("مسیر نامعتبر است")
                report["stage"] = "WebSocket"
                key = base64.b64encode(secrets.token_bytes(16)).decode()
                sock.sendall((f"GET {path} HTTP/1.1\r\nHost: {host}\r\nConnection: Upgrade\r\n"
                              f"Upgrade: websocket\r\nSec-WebSocket-Version: 13\r\nSec-WebSocket-Key: {key}\r\n\r\n").encode())
                buf = b""
                while b"\r\n\r\n" not in buf and len(buf) < 16384:
                    sock.settimeout(max(.1, 12-(time.monotonic()-start)))
                    if time.monotonic()-start > 12:
                        raise TimeoutError
                    chunk = sock.recv(2048)
                    if not chunk:
                        break
                    buf += chunk
                head = buf.partition(b"\r\n\r\n")[0].decode("latin1").split("\r\n")
                headers = {k.strip().lower(): v.strip() for k, _, v in (line.partition(":") for line in head[1:])}
                match = re.match(r"HTTP/1\.[01] (\d{3})\b", head[0])
                report["status"] = int(match[1]) if match else 0
                expected = base64.b64encode(hashlib.sha1((key+"258EAFA5-E914-47DA-95CA-C5AB0DC85B11").encode()).digest()).decode()
                if (report["status"] == 101 and b"\r\n\r\n" in buf and headers.get("sec-websocket-accept") == expected
                        and headers.get("upgrade", "").lower() == "websocket"
                        and "upgrade" in _comma(headers.get("connection", "").lower())):
                    report["stage"] = "upgraded"
    except ssl.SSLCertVerificationError:
        report["stage"] = "certificate"
    except OSError:
        pass
    finally:
        report["ms"] = round((time.monotonic()-start)*1000)
    return report


@app.post("/api/arvan/check/<int:iid>")
@auth
def arvan_check(iid):
    ib = q("SELECT * FROM inbounds WHERE id=? AND proto IN ('vless','trojan')", (iid,), True)
    host = arvan_domain(body().get("host"))
    o = xcfg_of(ib) if ib else {}
    if host not in o.get("arvan_hosts", "").split(","):
        raise Err("دامنه روی این اینباند ثبت نشده است")
    if not _ARVAN_PROBES.acquire(False):
        raise Err("تست‌های قبلی هنوز در حال اجرا هستند")
    try:
        return jsonify(_arvan_probe(host, o))
    finally:
        _ARVAN_PROBES.release()



WARP_PORT = 40000


def warp_port_check():
    if (WARP_PORT in (panel_cfg()["port"], RUN["port"]) or WARP_PORT in _api_ports(0)
            or q("SELECT id FROM inbounds WHERE port=? AND COALESCE(node_id,0)=0", (WARP_PORT,))
            or q("SELECT port FROM tor_locs WHERE port IN (?,?)", (WARP_PORT, WARP_PORT-1))):
        raise Err("پورت محلی 40000 تداخل دارد")


@app.get("/api/warp")
@auth
def warp_test():
    warp_port_check()
    rc, out, _ = run(["curl", "-q", "--noproxy", "", "--socks5-hostname", "127.0.0.1:40000",
                      "-fsS", "--max-time", "8", "https://www.cloudflare.com/cdn-cgi/trace"], timeout=10)
    trace = dict(line.split("=", 1) for line in out.splitlines() if "=" in line)
    return jsonify(connected=not rc and trace.get("warp") in ("on", "plus"),
                   installed=bool(shutil.which("warp-cli")), country=trace.get("loc", "") if not rc else "")


# Self-contained recovery media. Only run from a private directory on a fresh machine.
_RESTORE = r"""#!/bin/bash
set -euo pipefail
umask 077
cd "$(dirname "$0")"
DIR=/opt/sepipanel
SVC=/etc/systemd/system/sepipanel.service
WATCH=/etc/systemd/system/sepipanel-watch.service
[ "$(id -u)" = 0 ] && [ -d /run/systemd/system ] || exit 41
for f in "$DIR" "$SVC" "$WATCH" /usr/local/bin/sepipanel; do
    if [ -e "$f" ] || [ -L "$f" ]; then exit 42; fi
done
sha256sum --check --quiet manifest
python3 - <<'CHECK'
import sqlite3
db=sqlite3.connect("sepipanel.db")
if db.execute("pragma integrity_check").fetchall()!=[("ok",)] or db.execute("pragma foreign_key_check").fetchone():
    raise SystemExit(43)
CHECK
@@FLAGS@@
umask 022
command -v apt-get >/dev/null || { echo "فقط Ubuntu/Debian پشتیبانی می‌شود"; exit 1; }
export DEBIAN_FRONTEND=noninteractive

echo ">> نصب پیش‌نیازها..."
apt-get update -y
apt-get install -y wireguard wireguard-tools iptables iproute2 python3 python3-pip python3-flask python3-qrcode python3-cryptography python3-paramiko curl ca-certificates certbot

# اگر نسخه‌های apt موجود نبود، با pip نصب شود
python3 -c "import flask" 2>/dev/null || pip3 install flask --break-system-packages
python3 -c "import qrcode" 2>/dev/null || pip3 install qrcode --break-system-packages || true
python3 -c "import paramiko" 2>/dev/null || apt-get install -y python3-paramiko || pip3 install paramiko --break-system-packages || true   # برای ساخت تانل BackPack با SSH

if [ "${AWG:-0}" = "1" ]; then
  echo ">> نصب AmneziaWG..."
  apt-get install -y software-properties-common
  add-apt-repository -y ppa:amnezia/ppa || true
  apt-get update -y
  apt-get install -y amneziawg amneziawg-tools || echo "نصب AmneziaWG ناموفق بود؛ ادامه بدون آن"
fi

if [ "${L2TP:-0}" = "1" ]; then
  echo ">> نصب L2TP/IPsec..."
  apt-get install -y xl2tpd strongswan || echo "نصب xl2tpd/strongswan ناموفق بود؛ ادامه بدون آن"
  apt-get install -y strongswan-starter || true
fi

if [ "${OVPN:-0}" = "1" ]; then
  echo ">> نصب OpenVPN..."
  apt-get install -y openvpn openssl || echo "نصب openvpn ناموفق بود؛ ادامه بدون آن"
fi

if [ "${TOR:-0}" = "1" ]; then
  echo ">> نصب Tor (برای لوکیشن‌های Tor)..."
  apt-get install -y tor tor-geoipdb obfs4proxy || apt-get install -y tor tor-geoipdb || echo "نصب Tor ناموفق بود؛ هنگام ساخت اولین لوکیشن Tor دوباره تلاش می‌شود"
  systemctl disable --now tor tor@default 2>/dev/null || true
fi

if [ "${XRAY:-0}" = "1" ] && [ ! -x /usr/local/bin/xray ]; then
  echo ">> نصب Xray-core..."
  python3 - <<'PYX' || echo "نصب Xray ناموفق بود؛ هنگام ساخت اینباند Xray (VLESS/Shadowsocks/Trojan) دوباره تلاش می‌شود"
import platform, urllib.request, zipfile, tempfile, os, shutil
a = {"x86_64": "64", "amd64": "64", "aarch64": "arm64-v8a", "arm64": "arm64-v8a", "armv7l": "arm32-v7a"}[platform.machine().lower()]
d = tempfile.mkdtemp(); z = d + "/x.zip"
urllib.request.urlretrieve(f"https://github.com/XTLS/Xray-core/releases/latest/download/Xray-linux-{a}.zip", z)
with zipfile.ZipFile(z) as f, f.open("xray") as src, open("/usr/local/bin/xray", "wb") as dst:
    shutil.copyfileobj(src, dst)
os.chmod("/usr/local/bin/xray", 0o755)
PYX
fi
echo ">> ساخت سرویس systemd..."
cat > "$SVC" <<UNIT
[Unit]
Description=SepiPanel
After=network-online.target
Wants=network-online.target

[Service]
WorkingDirectory=$DIR
ExecStart=/usr/bin/python3 $DIR/sepipanel.py
Restart=always
RestartSec=3

[Install]
WantedBy=multi-user.target
UNIT
cat > "$WATCH" <<UNIT
[Unit]
Description=SepiPanel local availability monitor
After=network-online.target sepipanel.service

[Service]
WorkingDirectory=$DIR
ExecStart=/usr/bin/python3 $DIR/sepipanel.py --watch
Restart=always
RestartSec=10
UMask=0077

[Install]
WantedBy=multi-user.target
UNIT
systemctl daemon-reload
systemctl enable sepipanel-watch >/dev/null 2>&1
systemctl enable sepipanel >/dev/null 2>&1

umask 077
mkdir -m 700 "$DIR"
install -m 600 sepipanel.db sepipanel.py "$DIR/"
install -m 755 sepipanel.sh /usr/local/bin/sepipanel
for f in .alerts.json tls-*.pem; do
    if [ -f "$f" ]; then install -m 600 "$f" "$DIR/"; fi
done
for f in backpack-*.toml; do
    if [ -f "$f" ]; then install -m 600 "$f" "$DIR/"; fi
done
echo 'iwasSepi/sepipanel main' > "$DIR/.repo"
python3 -m py_compile "$DIR/sepipanel.py"
systemctl start sepipanel
sleep 5
systemctl is-active --quiet sepipanel
systemctl start sepipanel-watch
systemctl is-active --quiet sepipanel-watch
cd "$DIR"
python3 -c 'import sepipanel as p, sys; sys.exit(0 if p._loopback_healthy() else 44)'
"""

_MOVE_LOCK = threading.Lock()
_MOVE_MENU = "/usr/local/bin/sepipanel"


def migration_pack(folder, old="", new=""):
    from contextlib import closing
    from pathlib import Path
    import tarfile
    root = Path(folder)
    shutil.copyfile(__file__, root/"sepipanel.py")
    shutil.copyfile(_MOVE_MENU, root/"sepipanel.sh")
    if os.path.isfile(_NOTIFY_FILE):
        shutil.copyfile(_NOTIFY_FILE, root/".alerts.json")
    for config in Path(BP_DIR).glob("*.toml"):
        if (not config.is_symlink() and config.is_file()
                and re.fullmatch(r"[a-zA-Z0-9_-]+\.toml", config.name)):
            shutil.copyfile(config, root/("backpack-"+config.name))
    flags = set()

    def cert_pair(cert, key):
        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        names = []
        for path, kind in ((cert, "CERTIFICATE"), (key, "(?:EC |RSA |DSA |)PRIVATE KEY")):
            if not os.path.isfile(path) or os.path.getsize(path) > 1024*1024:
                raise Err("فایل TLS در دسترس نیست")
            name = "tls-"+secrets.token_hex(8)+".pem"
            data = Path(path).read_text()
            blocks = re.findall(r"-----BEGIN "+kind+r"-----[a-zA-Z0-9+/=\s]+-----END "+kind+r"-----", data)
            (root/name).write_text("\n".join(blocks)+"\n")
            names.append(name)
        ctx.load_cert_chain(str(root/names[0]), str(root/names[1]), password="")
        return ["/opt/sepipanel/"+n for n in names]

    with closing(sqlite3.connect(DB_PATH)) as src, closing(sqlite3.connect(root/"sepipanel.db")) as db:
        src.backup(db)
        settings = dict(db.execute("SELECT k,v FROM settings"))
        db.execute("DELETE FROM settings WHERE k IN ('secret_key','watch_live','watch_failures')")
        if settings.get("tls_cert") or settings.get("tls_key"):
            settings["tls_cert"], settings["tls_key"] = cert_pair(settings["tls_cert"], settings["tls_key"])
            for k in ("tls_cert", "tls_key"):
                db.execute("UPDATE settings SET v=? WHERE k=?", (settings[k], k))
        if old and new:
            db.execute("UPDATE inbounds SET endpoint=? WHERE endpoint=? AND COALESCE(node_id,0)=0", (new, old))
            for k in ("public_url", "panel_domain"):
                val = settings.get(k, "")
                if val == old or urlsplit(val).hostname == old:
                    db.execute("UPDATE settings SET v=? WHERE k=?", (val.replace(old, new, 1), k))
        db.row_factory = sqlite3.Row
        if db.execute("SELECT 1 FROM tor_locs").fetchone():
            flags.add("TOR")
        for ib in db.execute("SELECT * FROM inbounds WHERE COALESCE(node_id,0)=0").fetchall():
            if is_awg(ib):
                flags.add("AWG")
            if is_ovpn(ib):
                flags.add("OVPN")
            if ib["proto"] == "l2tp":
                flags.add("L2TP")
            if is_vless(ib):
                flags.add("XRAY")
                o = xcfg_of(ib)
                if o["security"] == "tls" and o["tls_mode"] == "files":
                    o["tls_cert"], o["tls_key"] = cert_pair(o["tls_cert"], o["tls_key"])
                    db.execute("UPDATE inbounds SET xcfg=? WHERE id=?", (json.dumps(o), ib["id"]))
        db.commit()
        db.row_factory = None
        if db.execute("pragma integrity_check").fetchall() != [("ok",)] or db.execute("pragma foreign_key_check").fetchone():
            raise Err("بررسی سلامت پایگاه داده ناموفق بود")
        db.execute("PRAGMA journal_mode=DELETE")
    (root/"restore.sh").write_text(_RESTORE.replace("@@FLAGS@@", "\n".join(k+"=1" for k in sorted(flags))))
    files = list(root.iterdir())
    (root/"manifest").write_text("".join(hashlib.sha256(f.read_bytes()).hexdigest()+"  "+f.name+"\n" for f in files))
    archive = root/"panel.tar.gz"
    with tarfile.open(archive, "w:gz") as tar:
        for f in files+[root/"manifest"]:
            tar.add(f, arcname=f.name)
    return archive


def migration_job(j, host, port, fingerprint, credential, old):
    from contextlib import closing
    try:
        j["msg"] = "بررسی هویت سرور مقصد"
        with closing(socket.create_connection((host, port), timeout=12)) as sock, _paramiko().Transport(sock) as tr:
            tr.start_client(timeout=15)
            digest = hashlib.sha256(tr.get_remote_server_key().asbytes()).digest()
            if not hmac.compare_digest(base64.b64encode(digest).decode().rstrip("="), fingerprint):
                raise Err("اثر انگشت SSH مطابقت ندارد؛ رمز ارسال نشد")
            j["msg"] = "ورود به مقصد"
            tr.auth_timeout = 15
            if credential.startswith("-----BEGIN "):
                tr.auth_publickey("root", _pkey(credential))
            else:
                tr.auth_password("root", credential, fallback=False)
            tr.set_keepalive(20)
            remote = "/root/.sepi-"+secrets.token_hex(16)
            with tr.open_sftp_client() as ftp, tempfile.TemporaryDirectory() as folder:
                ftp.get_channel().settimeout(90)
                import errno
                for path in ("/opt/sepipanel", "/usr/local/bin/sepipanel", "/etc/systemd/system/sepipanel.service",
                             "/etc/systemd/system/sepipanel-watch.service"):
                    try:
                        ftp.lstat(path)
                    except OSError as e:
                        if e.errno != errno.ENOENT:
                            raise
                    else:
                        raise Err("مقصد از قبل پنل دارد؛ نصب متوقف شد")
                j["msg"] = "ساخت و بررسی بسته"
                archive = migration_pack(folder, old, host)
                ftp.mkdir(remote, mode=0o700)
                try:
                    j["msg"] = "انتقال امن بسته"
                    ftp.put(str(archive), remote+"/panel.tar.gz")
                    j["msg"] = "نصب و کنترل سرویس‌ها روی مقصد"
                    with tr.open_session(timeout=15) as chan:
                        chan.settimeout(1800)
                        chan.exec_command("cd "+remote+" && (umask 077; tar xzf panel.tar.gz && bash restore.sh) >install.log 2>&1")
                        chan.recv(1)
                        code = chan.recv_exit_status()
                    if code == 42:
                        raise Err("مقصد از قبل پنل دارد؛ نصب متوقف شد")
                    if code:
                        raise Err("نصب کامل نشد؛ وضعیت مقصد را بررسی کنید")
                    j["msg"] = "هر دو سرویس فعال‌اند؛ قبل از تغییر DNS، ساب و اینباندها را تست کنید"
                finally:
                    with tr.open_session(timeout=10) as cleanup:
                        cleanup.settimeout(10)
                        cleanup.exec_command("rm -rf -- "+remote)
                        cleanup.recv(1)
    except Err:
        raise
    except Exception:
        raise Err("خطا در مرحلهٔ "+j["msg"]) from None
    finally:
        _MOVE_LOCK.release()


@app.post("/api/migrate")
@auth
def migrate_panel():
    if not request.is_secure and (request.remote_addr not in ("127.0.0.1", "::1")
                                  or urlsplit(request.host_url).hostname not in ("localhost", "127.0.0.1", "::1")):
        raise Err("از HTTPS یا تونل محلی استفاده کنید")
    d = body()
    ip = request.remote_addr or "?"
    n, t = FAILS.get(ip, (0, now()))
    if now()-t > 300:
        n, t = 0, now()
    if n >= 6:
        return jsonify(error="تلاش‌های زیاد؛ چند دقیقه بعد دوباره امتحان کنید"), 429
    if not check_login(admin_user(), str(d.get("password") or "")):
        FAILS[ip] = (n+1, t)
        raise Err("رمز مدیر اشتباه است")
    if d.get("download") is True:
        from flask import send_file
        with tempfile.TemporaryDirectory() as folder:
            try:
                stream = open(migration_pack(folder), "rb")
            except (OSError, sqlite3.Error):
                raise Err("بسته ساخته نشد؛ نصب منوی sepipanel، دیتابیس و TLS را بررسی کنید") from None
            resp = send_file(stream, mimetype="application/gzip", as_attachment=True, download_name="sepipanel.tar.gz")
            resp.headers["Cache-Control"] = "no-store"
            return resp
    try:
        host = str(ipaddress.IPv4Address(str(d["host"])))
        old = str(ipaddress.IPv4Address(str(d["old"]))) if d.get("old") else ""
    except (ValueError, KeyError):
        raise Err("IPv4 نامعتبر است")
    port = num(d.get("port"), 22, 1, 65535, "SSH")
    fp = str(d.get("fingerprint", "")).strip().split("SHA256:")[-1].rstrip("=")
    credential = str(d.get("credential") or "")
    if not credential or not re.fullmatch("[A-Za-z0-9+/]{43}", fp) or host == old:
        raise Err("رمز یا کلید، مقصد و اثر انگشت SHA256 را بررسی کنید")
    if not _MOVE_LOCK.acquire(False):
        raise Err("یک انتقال در حال اجراست")
    return jsonify(job=tor_job_start(migration_job, host, port, fp, credential, old))



_WARP_LOCK = threading.Lock()


def warp_setup(j):
    with _WARP_LOCK:
        warp_port_check()
        if not _bindable(WARP_PORT):
            raise Err("پورت 40000 در حال استفاده است؛ ابتدا اتصال را تست کنید")
        if not shutil.which("warp-cli"):
            j["msg"] = "نصب بستهٔ رسمی Cloudflare"
            script = r"""set -euo pipefail
export DEBIAN_FRONTEND=noninteractive
. /etc/os-release
[[ "$ID" = ubuntu || "$ID" = debian ]]
[[ "$VERSION_CODENAME" =~ ^[a-z]+$ ]]
apt-get update
apt-get install -y gnupg curl ca-certificates
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
curl -q -fsS https://pkg.cloudflareclient.com/pubkey.gpg | gpg --dearmor > "$tmp/key"
install -m 644 "$tmp/key" /usr/share/keyrings/cloudflare-warp-archive-keyring.gpg
echo "deb [signed-by=/usr/share/keyrings/cloudflare-warp-archive-keyring.gpg] https://pkg.cloudflareclient.com/ $VERSION_CODENAME main" > /etc/apt/sources.list.d/cloudflare-client.list
apt-get update
apt-get install -y cloudflare-warp"""
            if run(["bash", "-c", script], timeout=600)[0]:
                raise Err("نصب Cloudflare WARP ناموفق بود؛ مخزن و نسخهٔ سیستم‌عامل را بررسی کنید")
        if run(["systemctl", "enable", "--now", "warp-svc"], timeout=45)[0]:
            raise Err("سرویس warp-svc اجرا نشد")
        time.sleep(2)
        cli = ["warp-cli", "--accept-tos"]
        j["msg"] = "تنظیم پراکسی محلی"
        if run(cli+["registration", "show"])[0] == 0:
            raise Err("ثبت‌نام موجود تغییر نکرد؛ از تنظیمات WARP سرور حالت Proxy را فعال کنید")
        for cmd in ("registration new", "tunnel protocol set MASQUE", "mode proxy", "connect"):
            if run(cli+cmd.split(), timeout=60)[0]:
                raise Err("خطای warp-cli در "+cmd)
        j["msg"] = "درخواست اتصال ارسال شد؛ وضعیت را تست کنید"


@app.post("/api/warp/setup")
@auth
def warp_install():
    if body().get("consent") is not True:
        raise Err("پذیرش شرایط Cloudflare الزامی است")
    if _WARP_LOCK.locked():
        raise Err("نصب در حال اجراست")
    return jsonify(job=tor_job_start(warp_setup))



@app.get("/api/tor")
@auth
def tor_state():
    tor_scan_load()
    ver = ""
    if tor_bin():
        ver = (run([tor_bin(), "--version"], timeout=6)[1] or "").splitlines()[0:1]
        ver = ver[0] if ver else ""
    return jsonify(installed=bool(tor_bin()), version=ver, bridges=setting("tor_bridges", ""),
                   locs=[tor_loc_info(r) for r in q("SELECT * FROM tor_locs ORDER BY cc")],
                   scan=dict(state=TOR_SCAN["state"], ts=TOR_SCAN["ts"], err=TOR_SCAN["err"], data=TOR_SCAN["data"]),
                   countries=tor_brief()["countries"], now=now(), mem_mb=80)


@app.post("/api/tor/scan")
@auth
def tor_scan_api():
    tor_scan_start()
    return jsonify(ok=True)


@app.get("/api/tor/job/<jid>")
@auth
def tor_job_state(jid):
    j = TOR_JOBS.get(jid)
    if not j:
        raise Err("کار پیدا نشد")
    return jsonify(state=j["state"], error=j["error"], res=j["res"], msg=j["msg"])


@app.post("/api/tor/<cc>/enable")
@auth
def tor_enable(cc):
    return jsonify(ok=True, job=tor_job_start(_job_enable, _tor_cc(cc)))


@app.post("/api/tor/<cc>/restart")
@auth
def tor_restart(cc):
    return jsonify(ok=True, job=tor_job_start(_job_restart, _tor_cc(cc)))


@app.post("/api/tor/<cc>/test")
@auth
def tor_test(cc):
    return jsonify(ok=True, job=tor_job_start(_job_test, _tor_cc(cc)))


@app.delete("/api/tor/<cc>")
@auth
def tor_delete(cc):
    cc = _tor_cc(cc)
    if not tor_row(cc):
        raise Err("این لوکیشن فعال نیست")
    us = tor_users(cc)
    if us:
        raise Err(f"این لوکیشن توسط اینباند {', '.join(us)} استفاده می‌شود؛ اول اینباند را حذف کنید یا خروجی‌اش را عوض کنید")
    tor_remove(cc)
    return jsonify(ok=True)


@app.put("/api/tor/bridges")
@auth
def tor_bridges_save():
    br = parse_bridges(body().get("bridges"))
    set_setting("tor_bridges", "\n".join(br))
    return jsonify(ok=True, job=tor_job_start(_job_bridges), count=len(br))


@app.post("/api/update/check")
@auth
def update_check_api():
    check_update()
    return jsonify(update_info())


@app.get("/api/state")
@auth_any
def state():
    if getattr(g, "via_key", False):
        return jsonify(error="با کلید API از /api/v1 استفاده کنید"), 403
    return state_super() if g.role == "super" else state_admin()


def owned(cid):
    """کلاینت را برمی‌گرداند؛ ادمین فقط به کلاینت‌های خودش دسترسی دارد."""
    c = q("SELECT * FROM clients WHERE id=?", (cid,), True) or abort(404)
    if g.role == "admin" and c["owner_id"] != g.aid:
        abort(404)
    return c


def require_active_admin():
    if g.role != "admin":
        return
    st = admin_state(q("SELECT * FROM admins WHERE id=?", (g.aid,), True))
    if st != "active":
        raise Err({"expired": "اعتبار حساب شما تمام شده", "limit": "حجم حساب شما تمام شده",
                   "disabled": "حساب شما غیرفعال است"}[st] + "؛ برای تمدید با مدیر تماس بگیرید")


def admin_links(cid, links):
    """لینک‌های کلاینت یک ادمین: فقط اینباندهای فعال؛ تنظیمات ویژه (IP/DNS/AllowedIPs...) را نمی‌تواند تغییر دهد."""
    def keep(cur):
        return dict(inbound_id=cur["inbound_id"], ip4=cur["ip4"], allowed_ips=cur["allowed_ips"], keepalive=cur["keepalive"],
                    dns=cur["dns"], mtu=cur["mtu"] or "", extra_allowed=cur["extra_allowed"])
    out, ids = [], set()
    for L in links or []:
        iid = num(L.get("inbound_id"))
        if iid in ids:
            continue
        if not q("SELECT 1 FROM inbounds WHERE id=? AND enabled=1", (iid,), True):
            raise Err("اینباند انتخاب‌شده فعال نیست یا وجود ندارد")
        ids.add(iid)
        cur = q("SELECT * FROM client_inbound WHERE client_id=? AND inbound_id=?", (cid, iid), True) if cid else None
        out.append(keep(cur) if cur else dict(inbound_id=iid))
    if cid:   # لینک به اینباندی که الان غیرفعال شده و ادمین نمی‌بیند، دست‌نخورده بماند
        for r in q("""SELECT ci.*, ib.enabled AS ib_en FROM client_inbound ci JOIN inbounds ib ON ib.id=ci.inbound_id
                      WHERE ci.client_id=?""", (cid,)):
            if r["inbound_id"] not in ids and not r["ib_en"]:
                out.append(keep(r))
    if not out:
        raise Err("حداقل یک اینباند انتخاب کنید")
    return out


# ------------------------------ مدیریت ادمین‌ها (فقط مدیر اصلی) ------------------------------
def parse_admin(d, cur=None):
    user = str(d.get("username") or "").strip()
    if not re.fullmatch(r"[A-Za-z0-9_.\-]{3,32}", user):
        raise Err("نام کاربری ادمین باید ۳ تا ۳۲ حرف انگلیسی/عدد/_ . - باشد")
    if user.lower() == admin_user().lower():
        raise Err("این نام کاربری برای مدیر اصلی است")
    if q("SELECT 1 FROM admins WHERE lower(username)=lower(?) AND id!=?", (user, cur["id"] if cur else 0), True):
        raise Err("این نام کاربری قبلاً استفاده شده")
    pw = str(d.get("password") or "")
    if (not cur or pw) and len(pw) < 8:
        raise Err("رمز عبور باید حداقل ۸ کاراکتر باشد")
    limit = _gb_bytes(d.get("limit_gb"))
    if cur and "limit_gb" not in d:
        limit = cur["limit_bytes"]
    return dict(username=user, password=pw, name=oneline(d.get("name"))[:64], note=str(d.get("note") or "")[:500],
                limit_bytes=limit, expiry=num(d.get("expiry"), 0, 0, 253402300799, "تاریخ انقضا"))


@app.post("/api/admins")
@auth
def admin_create():
    o = parse_admin(body())
    aid = x("""INSERT INTO admins(username,pass_hash,name,note,enabled,limit_bytes,used_bytes,expiry,ver,created)
               VALUES(?,?,?,?,1,?,0,?,?,?)""",
            (o["username"], hash_pw(o["password"]), o["name"], o["note"], o["limit_bytes"], o["expiry"],
             secrets.token_hex(8), now()))
    return jsonify(ok=True, id=aid)


@app.put("/api/admins/<int:aid>")
@auth
def admin_update(aid):
    cur = q("SELECT * FROM admins WHERE id=?", (aid,), True) or abort(404)
    data = body()
    o = parse_admin({**{k: cur[k] for k in ("username", "name", "note", "expiry")}, **data}, cur)
    changed = hash_pw(o["password"]) if o["password"] else None
    with transaction():
        x("UPDATE admins SET username=?, name=?, note=?, limit_bytes=?, expiry=? WHERE id=?",
          (o["username"], o["name"], o["note"], o["limit_bytes"], o["expiry"], aid))
        if changed:
            x("UPDATE admins SET pass_hash=?, ver=? WHERE id=?", (changed, secrets.token_hex(8), aid))
    return jsonify(ok=True, warn=apply_many(admin_inbounds(aid)))


@app.delete("/api/admins/<int:aid>")
@auth
def admin_delete(aid):
    q("SELECT 1 FROM admins WHERE id=?", (aid,), True) or abort(404)
    ids = admin_inbounds(aid)
    if body().get("delete_clients"):
        x("DELETE FROM clients WHERE owner_id=?", (aid,))
    else:
        x("UPDATE clients SET owner_id=0 WHERE owner_id=?", (aid,))
    x("DELETE FROM api_keys WHERE admin_id=?", (aid,))
    x("DELETE FROM admins WHERE id=?", (aid,))
    ADM_STATE.pop(aid, None)
    return jsonify(ok=True, warn=apply_many(ids))


@app.post("/api/admins/<int:aid>/toggle")
@auth
def admin_toggle(aid):
    a = q("SELECT * FROM admins WHERE id=?", (aid,), True) or abort(404)
    x("UPDATE admins SET enabled=? WHERE id=?", (0 if a["enabled"] else 1, aid))
    return jsonify(ok=True, warn=apply_many(admin_inbounds(aid)))


@app.post("/api/admins/<int:aid>/reset-traffic")
@auth
def admin_reset_traffic(aid):
    q("SELECT 1 FROM admins WHERE id=?", (aid,), True) or abort(404)
    x("UPDATE admins SET used_bytes=0 WHERE id=?", (aid,))
    return jsonify(ok=True, warn=apply_many(admin_inbounds(aid)))


@app.post("/api/admins/<int:aid>/renew")
@auth
def admin_renew(aid):
    with transaction():
        a = q("SELECT * FROM admins WHERE id=?", (aid,), True) or abort(404)
        d = body()
        extra = _gb_bytes(d.get("add_gb"))
        days = num(d.get("add_days"), 0, 0, 36500, "تعداد روز")
        lim, used, exp = a["limit_bytes"], a["used_bytes"], a["expiry"]
        if d.get("reset_usage"):
            used = 0
        if extra:
            lim = (lim or 0) + extra
            if lim >= 2**63:
                raise Err("حجم از محدودهٔ مجاز بیشتر است")
        if d.get("reset_time"):
            if not days:
                raise Err("برای ریست زمان، تعداد روز را وارد کنید (از همین الان شمرده می‌شود)")
            exp = now() + days * 86400
        elif days:
            exp = (max(exp, now()) if exp else now()) + days * 86400
        x("UPDATE admins SET limit_bytes=?, used_bytes=?, expiry=? WHERE id=?", (lim, used, exp, aid))
    return jsonify(ok=True, warn=apply_many(admin_inbounds(aid)))


@app.post("/api/inbounds")
@auth
def inbound_create():
    with _IB_WRITER:
        o = parse_inbound(body())
        with transaction():
            iid = x(f"INSERT INTO inbounds({','.join(IB_COLS)},enabled,created) VALUES({','.join('?' * len(IB_COLS))},1,?)",
                    [o[c] for c in IB_COLS] + [now()])
            if is_vless(o) or is_mt(o):
                xray_api_port({"id":iid})
    return jsonify(ok=True, id=iid, warn=apply_inbound(iid))


@app.put("/api/inbounds/<int:iid>")
@auth
@_write_inbound
def inbound_update(iid):
    cur = q("SELECT * FROM inbounds WHERE id=?", (iid,), True) or abort(404)
    d = body()
    o = parse_inbound(d, cur)
    candidate = {**dict(cur), **o}
    if cur["enabled"] and is_vless(cur) and not ib_node(cur) and xray_bin():
        with tempfile.TemporaryDirectory() as stage:
            path = os.path.join(stage, "preflight.json")
            rc, _, _ = _check_local_xray(xray_build(candidate), path)
            if rc:
                raise Err("کانفیگ جدید توسط Xray تأیید نشد. اینباند قبلی تغییری نکرد")
    issued = {}
    rotate = is_ovpn(cur) and candidate["pki"] != cur["pki"]
    if is_ovpn(cur):
        for r in q("SELECT client_id,ovpn_cn,ovpn_crt,ovpn_key FROM client_inbound WHERE inbound_id=?", (iid,)):
            if rotate or not (r["ovpn_cn"] and r["ovpn_crt"] and r["ovpn_key"]):
                issued[r["client_id"]] = _issue_cert(candidate)
    with APPLY_LOCK:
        with transaction():
            prior = {r["client_id"]:r for r in q("SELECT * FROM client_inbound WHERE inbound_id=?", (iid,))}
            if q("SELECT * FROM inbounds WHERE id=?", (iid,), True) != cur:
                raise Err("اطلاعات اینباند تغییر کرده است. دوباره تلاش کنید")
            if is_ovpn(cur):
                for r in q("SELECT client_id,ovpn_cn,ovpn_crt,ovpn_key FROM client_inbound WHERE inbound_id=?", (iid,)):
                    if rotate or not (r["ovpn_cn"] and r["ovpn_crt"] and r["ovpn_key"]):
                        _store_cert(r["client_id"], candidate, issued.get(r["client_id"]))
            x(f"UPDATE inbounds SET {','.join(c + '=?' for c in IB_COLS)} WHERE id=?", [o[c] for c in IB_COLS] + [iid])
            if not is_ovpn(cur):
                sync_inbound_clients(iid)
        if cur["enabled"]:
            stopped = True
            try:
                stopped = teardown(cur)
                failed = bool(stopped or apply_inbound(iid, restart=True))
            except Exception:
                failed = True
            if failed:
                # Do not touch accounting counters or recreate links concurrently removed by the operator.
                if not stopped:
                    try:
                        teardown(candidate)
                    except Exception:
                        event("inbound",iid,"sync","warn")
                with transaction():
                    x(f"UPDATE inbounds SET {','.join(c+'=?' for c in IB_COLS)} WHERE id=?", [cur[c] for c in IB_COLS]+[iid])
                    for cid, row in prior.items():
                        if is_ovpn(cur) and cid in issued:
                            x("""UPDATE client_inbound SET ovpn_cn=?,ovpn_crt=?,ovpn_key=?
                                 WHERE inbound_id=? AND client_id=? AND ovpn_cn=?""",
                              (row["ovpn_cn"],row["ovpn_crt"],row["ovpn_key"],iid,cid,issued[cid][2]))
                        elif cur["proto"] == "wg":
                            x("UPDATE client_inbound SET ip6=?,psk=? WHERE inbound_id=? AND client_id=?",
                              (row["ip6"],row["psk"],iid,cid))
                try:
                    restored = not apply_inbound(iid,restart=True)
                except Exception:
                    restored = False
                event("inbound",iid,"rollback" if restored else "rollback_failed","warn" if restored else "error",True)
                message = ("تغییر اعمال نشد. تنظیمات قبلی بازگردانی شد" if restored else
                           "تنظیمات قبلی در دیتابیس بازگردانی شد اما اجرای سرویس تأیید نشد. وضعیت اینباند را بررسی کنید")
                return jsonify(ok=False,applied=False,rolled_back=True,restored=restored,error=message), (409 if restored else 503)
        _invalidate_probe()
        w = ""
    tor_gc_safe()
    return jsonify(ok=True, warn=w)


@app.delete("/api/inbounds/<int:iid>")
@auth
@_write_inbound
def inbound_delete(iid):
    cur = q("SELECT * FROM inbounds WHERE id=?", (iid,), True) or abort(404)
    _protect_inbounds([iid])
    with APPLY_LOCK:
        if teardown(cur):
            raise Err("توقف سرویس اینباند تأیید نشد. حذف انجام نشد")
        x("DELETE FROM inbounds WHERE id=?", (iid,))
    _invalidate_probe()
    tor_gc_safe()
    return jsonify(ok=True)


@app.post("/api/inbounds/<int:iid>/toggle")
@auth
@_write_inbound
def inbound_toggle(iid):
    cur = q("SELECT * FROM inbounds WHERE id=?", (iid,), True) or abort(404)
    with APPLY_LOCK:
        x("UPDATE inbounds SET enabled=? WHERE id=?", (0 if cur["enabled"] else 1, iid))
        try:
            failed = bool(apply_inbound(iid, restart=True))
        except Exception:
            failed = True
        if failed:
            x("UPDATE inbounds SET enabled=? WHERE id=?", (cur["enabled"], iid))
            try:
                restored = not apply_inbound(iid, restart=True)
            except Exception:
                restored = False
            event("inbound",iid,"rollback" if restored else "rollback_failed","warn" if restored else "error",True)
            return jsonify(ok=False,rolled_back=True,restored=restored,
                           error="تغییر وضعیت انجام نشد. تنظیم قبلی بازگردانی شد" if restored else
                           "تنظیم قبلی ثبت شد، وضعیت سرویس را بررسی کنید"), (409 if restored else 503)
    return jsonify(ok=True)


@app.post("/api/inbounds/<int:iid>/restart")
@auth
def inbound_restart(iid):
    q("SELECT 1 FROM inbounds WHERE id=?", (iid,), True) or abort(404)
    return jsonify(ok=True, warn=apply_inbound(iid, restart=True))


@app.get("/api/inbounds/<int:iid>/conf")
@auth
def inbound_conf(iid):
    ib = q("SELECT * FROM inbounds WHERE id=?", (iid,), True) or abort(404)
    if is_mt(ib):
        return jsonify(conf=mt_config(ib,mask=True))
    return jsonify(conf=l2tp_summary(ib) if is_l2tp(ib) else ovpn_server_conf(ib, mask=True) if is_ovpn(ib) else xray_summary(ib) if is_vless(ib) else server_conf(ib, mask=True))


@app.get("/api/inbounds/<int:iid>/telegram")
@auth
def telegram_proxy(iid):
    ib = q("SELECT * FROM inbounds WHERE id=? AND proto='mtproto'",(iid,),True) or abort(404)
    result = mt_status(ib)
    if ib["enabled"] and mt_shared(ib):
        info = mt_links(ib,ib["private_key"])
        result.update(info,qr=qr_data_uri(info["link"]))
    return jsonify(result)


def create_clients(d):
    """ساخت یک یا چند کلاینت (مشترک بین پنل و API). برمی‌گرداند: (لیست id، پیام هشدار، آیا از قبل ساخته شده بود)"""
    b = parse_client_basic(d)
    count = num(d.get("count"), 1, 1, 200, "تعداد")
    ext = str(d.get("external_id") or "").strip()[:100]
    if ext and count != 1:
        raise Err("external_id فقط با count=1 کاربرد دارد")
    owner = g.aid if g.role == "admin" else 0
    kid = getattr(g, "key_id", 0)
    if kid:
        kr = q("SELECT * FROM api_keys WHERE id=?", (kid,), True)
        if kr and key_quota_state(kr) != "active":
            raise Err("حجم یا زمان این کلید API تمام شده؛ از پنل تمدیدش کنید")
    if ext:                                   # ایدمپوتنت: همان سفارش دوباره بیاید، کلاینت تکراری ساخته نمی‌شود
        old = q("SELECT id FROM clients WHERE ext_id=? AND owner_id=?", (ext, owner), True)
        if old:
            return [old["id"]], "", True
    gid=d.get("group_id")
    if "group_id" in d and ("links" in d or "inbounds" in d):
        raise Err("گروه و اینباند مستقیم را هم‌زمان نفرستید")
    target=_check_group_target(gid) if "group_id" in d else None
    links = _checked_links(d)
    if g.role == "admin":
        require_active_admin()
        if target is None:
            links = admin_links(0, links)
    if target is not None:
        links=[dict(inbound_id=iid) for iid in sorted(target)]
    cids, touched = [], set()
    staged = _stage_certs(links, count)
    pairs = []
    for _ in range(count):
        priv = gen_private()
        pairs.append((priv, pub_from_private(priv)))
    with transaction():
        if target is not None and _check_group_target(gid)!=target:
            raise Err("گروه حین ساخت کاربر تغییر کرده است. دوباره تلاش کنید")
        for i, (priv, pub) in enumerate(pairs):
            name = b["name"] if count == 1 else f"{b['name']}-{i + 1}"
            try:
                cid = x("""INSERT INTO clients(name,token,enabled,private_key,public_key,limit_bytes,expiry,note,created,reset_period,last_reset,owner_id,ext_id,key_id,max_users)
                           VALUES(?,?,1,?,?,?,?,?,?,?,?,?,?,?,?)""",
                        (name, secrets.token_urlsafe(16), priv, pub, b["limit_bytes"], b["expiry"], b["note"],
                         now(), b["reset_period"], now(), owner, ext, kid, b["max_users"]))
            except sqlite3.IntegrityError:        # دو درخواست هم‌زمان با یک external_id
                old = q("SELECT id FROM clients WHERE ext_id=? AND owner_id=?", (ext, owner), True) if ext else None
                if old:
                    return [old["id"]], "", True
                raise
            if gid is not None:
                x("UPDATE clients SET group_id=? WHERE id=?",(gid,cid))
            touched |= save_links(cid, links, staged, sync=False)
            cids.append(cid)
        for iid in touched:
            if not is_ovpn(q("SELECT proto FROM inbounds WHERE id=?", (iid,), True)):
                sync_inbound_clients(iid)
    return cids, apply_many(touched), False


@app.post("/api/clients")
@auth_any
def client_create():
    cids, warn, _ = create_clients(body())
    out = dict(ok=True, warn=warn)
    if getattr(g, "via_key", False):
        out["clients"] = [ser_client(q("SELECT * FROM clients WHERE id=?", (c,), True)) for c in cids]
    return jsonify(out)


@app.put("/api/clients/<int:cid>")
@auth_any
def client_update(cid):
    owned(cid)
    d = body()
    if "inbounds" in d or ("group_id" in d and "links" in d):
        raise Err("برای انتخاب گروه فقط group_id را ارسال کنید")
    plan=_move_plan([cid],d["group_id"]) if "group_id" in d else None
    links = _checked_links(d)
    if g.role == "admin":
        require_active_admin()
        if "links" in d:
            links = admin_links(cid, links)
    staged = _stage_certs(links, 1, cid)
    with transaction():
        cur = owned(cid)
        if cur["group_id"] is not None and "links" in d:
            raise Err("اتصال‌های این کاربر از گروه می‌آیند. گروه را ویرایش کنید")
        fields = {k: cur[k] for k in ("name", "note", "expiry", "reset_period", "max_users")}
        b = parse_client_basic({**fields, **d})
        if "limit_gb" not in d:
            b["limit_bytes"] = cur["limit_bytes"]
        x("""UPDATE clients SET name=?, note=?, limit_bytes=?, expiry=?, reset_period=?, max_users=?,
             last_reset=CASE WHEN reset_period!=? THEN ? ELSE last_reset END WHERE id=?""",
          (b["name"], b["note"], b["limit_bytes"], b["expiry"], b["reset_period"], b["max_users"], b["reset_period"], now(), cid))
        if plan:
            touched = _move_apply(d["group_id"],plan) | client_inbounds(cid)
        else:
            touched = save_links(cid, links, staged) if "links" in d else client_inbounds(cid)
        c = q("SELECT * FROM clients WHERE id=?", (cid,), True)
        if not c["enabled"] and c["reason"] in ("expired", "limit") and usage_state(c) == "active":
            x("UPDATE clients SET enabled=1, reason='' WHERE id=?", (cid,))
    return jsonify(ok=True, warn=apply_many(touched))


def client_inbounds(cid):
    return {r["inbound_id"] for r in q("SELECT inbound_id FROM client_inbound WHERE client_id=?", (cid,))}


@app.delete("/api/v1/clients/<int:cid>")
@app.delete("/api/clients/<int:cid>")
@auth_any
def client_delete(cid):
    owned(cid)
    ids = client_inbounds(cid)
    x("DELETE FROM clients WHERE id=?", (cid,))
    return jsonify(ok=True, warn=apply_many(ids))


@app.post("/api/clients/<int:cid>/toggle")
@auth_any
def client_toggle(cid):
    c = owned(cid)
    if c["enabled"]:
        x("UPDATE clients SET enabled=0, reason='disabled' WHERE id=?", (cid,))
    else:
        require_active_admin()
        if usage_state(c) != "active":
            raise Err("حجم یا اعتبار کلاینت تمام شده؛ اول تمدید یا ریست ترافیک کنید")
        x("UPDATE clients SET enabled=1, reason='' WHERE id=?", (cid,))
    return jsonify(ok=True, warn=apply_many(client_inbounds(cid)))


@app.post("/api/v1/clients/<int:cid>/reset-traffic")
@app.post("/api/clients/<int:cid>/reset-traffic")
@auth_any
def client_reset(cid):
    c = owned(cid)
    x("UPDATE clients SET up_bytes=0, down_bytes=0 WHERE id=?", (cid,))
    if not c["enabled"] and c["reason"] == "limit" and usage_state(q("SELECT * FROM clients WHERE id=?", (cid,), True)) == "active":
        x("UPDATE clients SET enabled=1, reason='' WHERE id=?", (cid,))
    return jsonify(ok=True, warn=apply_many(client_inbounds(cid)))


@app.post("/api/v1/clients/<int:cid>/reset-token")
@app.post("/api/clients/<int:cid>/reset-token")
@auth_any
def client_reset_token(cid):
    owned(cid)
    x("UPDATE clients SET token=? WHERE id=?", (secrets.token_urlsafe(16), cid))
    return jsonify(ok=True)


@app.post("/api/clients/<int:cid>/telegram/<int:iid>/rotate")
@_guard(False,allow_key=False)
def rotate_mt_key(cid,iid):
    with APPLY_LOCK:
        with transaction():
            owned(cid)
            require_active_admin()
            ib=q("SELECT * FROM inbounds WHERE id=? AND proto='mtproto'",(iid,),True)
            if not ib or mt_shared(ib):
                abort(404)
            if not q("SELECT 1 FROM client_inbound WHERE client_id=? AND inbound_id=?",(cid,iid),True):
                abort(404)
            x("UPDATE client_inbound SET vuuid=?,last_hs=0 WHERE client_id=? AND inbound_id=?",
              (secrets.token_hex(16),cid,iid))
        return jsonify(ok=True,warn=apply_many([iid]))


@app.post("/api/clients/<int:cid>/regen-keys")
@auth_any
def client_regen(cid):
    owned(cid)
    priv = gen_private()
    pub = pub_from_private(priv)
    links = [dict(inbound_id=iid) for iid in client_inbounds(cid)]
    staged = _stage_certs(links, 1)
    with transaction():
        owned(cid)
        x("UPDATE clients SET private_key=?, public_key=? WHERE id=?", (priv, pub, cid))
        for iid in client_inbounds(cid):
            ib = q("SELECT * FROM inbounds WHERE id=?", (iid,), True)
            if is_ovpn(ib):
                _store_cert(cid, ib, staged[iid].pop() if staged.get(iid) else None)
            elif is_l2tp(ib):
                x("UPDATE client_inbound SET l2tp_pass=? WHERE client_id=? AND inbound_id=?", (rand_secret(12), cid, iid))
            elif is_vless(ib) or is_mt(ib):
                x("UPDATE client_inbound SET vuuid='' WHERE client_id=? AND inbound_id=?", (cid, iid))
                sync_inbound_clients(iid)
            elif ib["use_psk"]:
                x("UPDATE client_inbound SET psk=? WHERE client_id=? AND inbound_id=?", (gen_psk(), cid, iid))
        x("""UPDATE client_inbound SET last_rx=0,last_tx=0 WHERE client_id=? AND inbound_id
             NOT IN (SELECT id FROM inbounds WHERE proto='mtproto')""", (cid,))
    return jsonify(ok=True, warn=apply_many(client_inbounds(cid)))


# ------------------------------ API عمومی (/api/v1) و کلیدهای API ------------------------------
# ربات تلگرام یا سایت با «کلید API» (هدر Authorization: Bearer ...) فقط کار با کلاینت‌ها را می‌تواند انجام دهد:
# ساخت، تمدید، فعال/غیرفعال، ریست ترافیک، حذف و خواندن لینک اشتراک. کلید هیچ‌وقت به تنظیمات، نودها، تانل و ادمین‌ها دسترسی ندارد.
def _v1_client(cid):
    return ser_client(q("SELECT * FROM clients WHERE id=?", (cid,), True))


@app.get("/api/v1/me")
@auth_any
def v1_me():
    out = dict(role=g.role)
    kr = q("SELECT * FROM api_keys WHERE id=?", (getattr(g, "key_id", 0),), True)
    if kr:
        out["key"] = ser_key(kr)
    if g.role == "admin":
        out["account"] = ser_admin(q("SELECT * FROM admins WHERE id=?", (g.aid,), True))
    return jsonify(out)


@app.get("/api/v1/inbounds")
@auth_any
def v1_inbounds():
    ups = up_ifaces()
    return jsonify(inbounds=[dict(id=r["id"], name=r["name"], remark=r["remark"], proto=r["proto"] or "wg", port=r["port"],
                                  node_id=ib_node(r), up=(r["name"] in ups) if not ib_node(r) else node_up(r))
                             for r in q("SELECT * FROM inbounds WHERE enabled=1 ORDER BY id") if not mt_shared(r)])


@app.get("/api/v1/clients")
@auth_any
def v1_clients():
    cond, args = [], []
    if g.role == "admin":
        cond.append("owner_id=?"); args.append(g.aid)
    if "group_id" in request.args:
        gid=request.args["group_id"]
        if not re.fullmatch(r"[1-9][0-9]{0,18}",gid):
            raise Err("شناسهٔ گروه نامعتبر است")
        cond.append("group_id=?"); args.append(_group_id(int(gid)))
    for key, col in (("name", "name"), ("token", "token"), ("external_id", "ext_id")):
        v = request.args.get(key)
        if v:
            cond.append(f"{col}=?"); args.append(v)
    s = request.args.get("q")
    if s:
        cond.append("(name LIKE ? OR note LIKE ?)"); args += [f"%{s}%", f"%{s}%"]
    w = (" WHERE " + " AND ".join(cond)) if cond else ""
    limit = num(request.args.get("limit"), 50, 1, 200, "limit")
    offset = num(request.args.get("offset"), 0, 0, None, "offset")
    total = q("SELECT COUNT(*) n FROM clients" + w, tuple(args), True)["n"]
    rows = q("SELECT * FROM clients" + w + " ORDER BY id DESC LIMIT ? OFFSET ?", tuple(args) + (limit, offset))
    return jsonify(total=total, clients=serialize_clients(rows))


@app.get("/api/v1/clients/<int:cid>")
@auth_any
def v1_client_get(cid):
    return jsonify(client=ser_client(owned(cid)))


@app.post("/api/v1/clients")
@auth_any
def v1_client_create():
    d = dict(body())
    ibs = d.get("inbounds")
    if ibs is not None and not d.get("links"):
        if not isinstance(ibs, list) or not ibs:
            raise Err("inbounds باید لیست id اینباندها باشد؛ مثلاً [1, 2]")
        d["links"] = [dict(inbound_id=num(i, 0, 1, None, "id اینباند")) for i in ibs]
    if d.get("days") not in (None, "") and not d.get("expiry"):
        days = num(d.get("days"), 0, 0, 36500, "تعداد روز")
        d["expiry"] = now() + days * 86400 if days else 0
    cids, warn, existed = create_clients(d)
    return jsonify(ok=True, existing=existed, warn=warn, clients=[_v1_client(c) for c in cids]), (200 if existed else 201)


@app.post("/api/v1/clients/<int:cid>/renew")
@auth_any
def v1_client_renew(cid):
    """تمدید/تغییر: add_gb و add_days نسبی‌اند (منفی = کم کردن)؛ limit_gb و days مقدار مطلق؛ reset_traffic مصرف را صفر می‌کند"""
    with transaction():
        c = owned(cid)
        d = body()
        if g.role == "admin":
            require_active_admin()
        lim, exp = c["limit_bytes"], c["expiry"]
        did = False
        if d.get("limit_gb") not in (None, ""):
            lim, did = _gb_bytes(d.get("limit_gb")), True
        if d.get("days") not in (None, ""):
            n = num(d.get("days"), 0, 0, 36500, "تعداد روز")
            exp, did = (now() + n * 86400 if n else 0), True
        if d.get("add_gb") not in (None, "", 0, "0"):
            try:
                lim = (lim or 0) + int(float(d.get("add_gb")) * 1024 ** 3)
            except Exception:
                raise Err("حجم نامعتبر است")
            if lim >= 2**63:
                raise Err("حجم از محدودهٔ مجاز بیشتر است")
            if lim <= 0:
                raise Err("با این کم کردن حجم صفر یا منفی می‌شود؛ برای نامحدود limit_gb را 0 بدهید")
            did = True
        if d.get("add_days") not in (None, "", 0, "0"):
            n = num(d.get("add_days"), 0, -36500, 36500, "تعداد روز")
            exp, did = (max(exp, now()) if exp else now()) + n * 86400, True
        mu = c["max_users"] or 0
        if d.get("max_users") not in (None, ""):
            mu, did = num(d.get("max_users"), 0, 0, 1000, "تعداد کاربر همزمان"), True
        reset = bool(d.get("reset_traffic"))
        if not (did or reset):
            raise Err("حداقل یکی از add_gb ، add_days ، limit_gb ، days ، max_users ، reset_traffic را بدهید")
        up, down = (0, 0) if reset else (c["up_bytes"], c["down_bytes"])
        x("UPDATE clients SET limit_bytes=?, expiry=?, up_bytes=?, down_bytes=?, max_users=? WHERE id=?", (lim, exp, up, down, mu, cid))
        c2 = q("SELECT * FROM clients WHERE id=?", (cid,), True)
        if not c2["enabled"] and c2["reason"] in ("expired", "limit") and usage_state(c2) == "active":
            x("UPDATE clients SET enabled=1, reason='' WHERE id=?", (cid,))
    return jsonify(ok=True, warn=apply_many(client_inbounds(cid)), client=_v1_client(cid))


@app.post("/api/v1/clients/<int:cid>/enable")
@auth_any
def v1_client_enable(cid):
    c = owned(cid)
    require_active_admin()
    if usage_state(c) != "active":
        raise Err("حجم یا اعتبار کلاینت تمام شده؛ اول renew بزنید")
    x("UPDATE clients SET enabled=1, reason='' WHERE id=?", (cid,))
    return jsonify(ok=True, warn=apply_many(client_inbounds(cid)), client=_v1_client(cid))


@app.post("/api/v1/clients/<int:cid>/disable")
@auth_any
def v1_client_disable(cid):
    owned(cid)
    x("UPDATE clients SET enabled=0, reason='disabled' WHERE id=?", (cid,))
    return jsonify(ok=True, warn=apply_many(client_inbounds(cid)), client=_v1_client(cid))


def key_quota_state(k):
    """وضعیت سهمیه‌ی کلید (غیرفعال بودن کلید حساب نمی‌شود؛ فقط حجم و زمان)"""
    if k["expiry"] and now() >= k["expiry"]:
        return "expired"
    if k["limit_bytes"] and k["used_bytes"] >= k["limit_bytes"]:
        return "limit"
    return "active"


def key_inbounds(kid):
    return {r["inbound_id"] for r in q(
        "SELECT ci.inbound_id FROM client_inbound ci JOIN clients c ON c.id=ci.client_id WHERE c.key_id=?", (kid,))}


def ser_key(r):
    a = q("SELECT username FROM admins WHERE id=?", (r["admin_id"],), True) if r["admin_id"] else None
    acc = ("ادمین: " + a["username"]) if a else ("ادمینِ حذف‌شده" if r["admin_id"] else "مدیر اصلی")
    st = "disabled" if not r["enabled"] else key_quota_state(r)
    return dict(id=r["id"], name=r["name"], prefix=r["prefix"], admin_id=r["admin_id"], account=acc,
                enabled=bool(r["enabled"]), created=r["created"], last_used=r["last_used"],
                limit_bytes=r["limit_bytes"], used_bytes=r["used_bytes"], expiry=r["expiry"], state=st,
                clients=q("SELECT COUNT(*) n FROM clients WHERE key_id=?", (r["id"],), True)["n"])


def _own_key(kid):
    r = q("SELECT * FROM api_keys WHERE id=?", (kid,), True) or abort(404)
    if g.role == "admin" and r["admin_id"] != g.aid:
        abort(404)
    return r


def _gb_bytes(v, label="حجم"):
    try:
        gb = Decimal(str(0 if v in (None, "") else v))
        if not gb.is_finite() or not 0 <= gb < 2**33:
            raise ValueError
        size = int(gb * 1024**3)
        if size >= 2**63 or (gb and not size):
            raise ValueError
        return size
    except (InvalidOperation, ValueError, OverflowError):
        raise Err(f"{label} نامعتبر یا خارج از محدوده است")


@app.get("/api/apikeys")
@auth_adm
def apikey_list():
    if g.role == "admin":
        rows = q("SELECT * FROM api_keys WHERE admin_id=? ORDER BY id DESC", (g.aid,))
    else:
        rows = q("SELECT * FROM api_keys ORDER BY id DESC")
    return jsonify(keys=[ser_key(r) for r in rows])


@app.post("/api/apikeys")
@auth_adm
def apikey_create():
    d = body()
    name = oneline(d.get("name"))[:40]
    if not name:
        raise Err("یک نام برای کلید بنویسید")
    if g.role == "admin":
        require_active_admin()
        aid = g.aid                             # ادمین فقط برای خودش کلید می‌سازد
    else:
        aid = num(d.get("admin_id"), 0, 0, None, "ادمین")
        if aid and not q("SELECT 1 FROM admins WHERE id=?", (aid,), True):
            raise Err("ادمین انتخاب‌شده پیدا نشد")
    lim = _gb_bytes(d.get("limit_gb"), "حجم کلید")
    days = num(d.get("days"), 0, 0, 36500, "تعداد روز")
    key = "sp_" + secrets.token_urlsafe(32)
    x("INSERT INTO api_keys(name,key_hash,prefix,admin_id,enabled,created,last_used,limit_bytes,used_bytes,expiry) VALUES(?,?,?,?,1,?,0,?,0,?)",
      (name, hashlib.sha256(key.encode()).hexdigest(), key[:9], aid, now(), lim, now() + days * 86400 if days else 0))
    return jsonify(ok=True, key=key)          # فقط همین یک‌بار نمایش داده می‌شود؛ در دیتابیس فقط هش ذخیره است


@app.put("/api/apikeys/<int:kid>")
@auth_adm
def apikey_update(kid):
    """ویرایش نام و سهمیه‌ی کلید؛ limit_gb / days مقدار مطلق، add_gb / add_days تغییر نسبی (منفی = کم کردن)"""
    r = _own_key(kid)
    d = body()
    name = oneline(d.get("name") or r["name"])[:40]
    lim, exp, used = r["limit_bytes"], r["expiry"], r["used_bytes"]
    if d.get("limit_gb") not in (None, ""):
        lim = _gb_bytes(d.get("limit_gb"), "حجم کلید")
    if d.get("add_gb") not in (None, "", 0, "0"):
        try:
            lim = (lim or 0) + int(float(d.get("add_gb")) * 1024 ** 3)
        except Exception:
            raise Err("مقدار تغییر حجم نامعتبر است")
        if lim >= 2**63:
            raise Err("حجم از محدودهٔ مجاز بیشتر است")
        if lim <= 0:
            raise Err("با این کم کردن حجم صفر یا منفی می‌شود؛ برای نامحدود limit_gb را 0 بدهید")
    if d.get("days") not in (None, ""):
        n = num(d.get("days"), 0, 0, 36500, "تعداد روز")
        exp = now() + n * 86400 if n else 0
    if d.get("add_days") not in (None, "", 0, "0"):
        n = num(d.get("add_days"), 0, -36500, 36500, "تغییر روز")
        exp = (max(exp, now()) if exp else now()) + n * 86400
    if d.get("reset_usage"):
        used = 0
    x("UPDATE api_keys SET name=?, limit_bytes=?, expiry=?, used_bytes=? WHERE id=?", (name, lim, exp, used, kid))
    KEY_STATE[kid] = key_quota_state(q("SELECT * FROM api_keys WHERE id=?", (kid,), True))
    return jsonify(ok=True, warn=apply_many(key_inbounds(kid)))      # کلاینت‌های این کلید با سهمیه‌ی جدید قطع/وصل می‌شوند


@app.post("/api/apikeys/<int:kid>/toggle")
@auth_adm
def apikey_toggle(kid):
    r = _own_key(kid)
    x("UPDATE api_keys SET enabled=? WHERE id=?", (0 if r["enabled"] else 1, kid))
    return jsonify(ok=True)


@app.delete("/api/apikeys/<int:kid>")
@auth_adm
def apikey_delete(kid):
    _own_key(kid)
    x("DELETE FROM api_keys WHERE id=?", (kid,))
    x("UPDATE clients SET key_id=0 WHERE key_id=?", (kid,))      # کلاینت‌ها می‌مانند، فقط دیگر به سهمیه‌ی این کلید وصل نیستند
    KEY_STATE.pop(kid, None)
    return jsonify(ok=True)


@app.get("/api/docs")
@auth_adm
def api_docs():
    return jsonify(html=api_docs_html(base_url()))


def api_docs_html(base):
    def code(s):
        return ('<div class="cb"><button class="s cp" onclick="copy(this.nextElementSibling.innerText)">کپی</button><pre><code>'
                + html.escape(s.strip("\n").replace("@@B@@", base)) + "</code></pre></div>")

    def ep(m, path, desc, params=(), ex=None, resp=None):
        cls = {"GET": "get", "POST": "post", "PUT":"post", "DELETE": "del"}[m]
        o = f'<div class="ep"><div><span class="m {cls}">{m}</span><code>{html.escape(path)}</code></div><p>{desc}</p>'
        if params:
            o += "<table><tr><th>پارامتر</th><th>توضیح</th></tr>" + "".join(
                f"<tr><td><code>{html.escape(a)}</code></td><td>{b}</td></tr>" for a, b in params) + "</table>"
        if ex:
            o += code(ex)
        if resp:
            o += '<p class="mut sm">نمونه پاسخ:</p>' + code(resp)
        return o + "</div>"

    H = []
    H.append("<h3>این بخش چه کاری می‌کند؟</h3><p>با API می‌توانید پنل را به ربات تلگرام، سایت یا هر نرم‌افزار دیگری وصل کنید تا فروش خودکار شود: مشتری پرداخت می‌کند ← ربات/سایت شما یک درخواست به پنل می‌فرستد ← پنل کلاینت را می‌سازد و <code>sub_url</code> (لینک اشتراک) را برمی‌گرداند ← شما همان لینک را به مشتری تحویل می‌دهید. تمدید، ریست ترافیک، غیرفعال‌سازی و حذف هم با همین API انجام می‌شود.</p>")
    H.append("<h3>شروع سریع</h3><ol>"
             "<li>(پیشنهادی) از تب «ادمین‌ها» یک ادمین مثلاً <code>bot</code> بسازید و برایش سقف حجم و زمان بگذارید. هرچه ربات بفروشد از همین سقف مصرف می‌شود؛ اگر کلید لو برود، خسارت از این سقف بیشتر نمی‌شود.</li>"
             "<li>بالای همین صفحه «+ کلید جدید» بزنید، همان ادمین را انتخاب کنید و کلید را کپی کنید. کلید فقط یک‌بار نمایش داده می‌شود و در پنل فقط هش آن ذخیره است.</li>"
             "<li>با دستور زیر امتحان کنید. اگر <code>role</code> برگشت، اتصال برقرار است:</li></ol>")
    H.append(code('curl -H "Authorization: Bearer sp_XXXXXXXX" @@B@@/api/v1/me'))
    H.append("<h3>احراز هویت و امنیت</h3><ul>"
             "<li>در هر درخواست یکی از این دو هدر را بفرستید: <code>Authorization: Bearer &lt;key&gt;</code> یا <code>X-API-Key: &lt;key&gt;</code>. هدر دیگری لازم نیست.</li>"
             "<li>کلید فقط به مسیرهای <code>/api/v1/…</code> (کلاینت‌ها و فهرست گروه‌ها و اینباندها) دسترسی دارد؛ تنظیمات، نودها، تانل، ادمین‌ها و کلیدها با کلید در دسترس نیستند.</li>"
             "<li>کلید را فقط روی سرور ربات/سایت نگه دارید؛ هرگز در کد سمت کاربر (مرورگر، اپ) یا پیام تلگرام نگذارید.</li>"
             "<li>حتماً آدرس پنل HTTPS باشد (دامنه و گواهی را در تب «تنظیمات» بگذارید)، وگرنه کلید روی شبکه لو می‌رود.</li>"
             "<li>هر کلید می‌تواند سقف حجم و زمان مخصوص خودش را داشته باشد؛ فقط مصرف کلاینت‌هایی که با همان کلید ساخته شده‌اند از آن کم می‌شود. تمام شدن سقف کلید، ساخت جدید را رد می‌کند و کلاینت‌های همان کلید را قطع می‌کند (<code>state: key</code>)؛ با تمدید سقف از پنل خودکار وصل می‌شوند. ادمین‌ها از همین تب کلیدهای خودشان را می‌سازند و سقفشان را کم و زیاد می‌کنند.</li>"
             "<li>برای قطع دسترسی، کلید را «غیرفعال» یا «حذف» کنید؛ بلافاصله اثر می‌کند. تلاش با کلید اشتباه محدود می‌شود (بعد از چند بار، کد 429).</li></ul>")
    H.append("<h3>فرمت درخواست و پاسخ</h3><p>بدنه‌ی درخواست‌ها JSON است (<code>Content-Type: application/json</code>) و همه‌ی پاسخ‌ها JSON. زمان‌ها Unix timestamp به ثانیه‌اند (<code>expiry</code> برابر 0 یعنی بدون انقضا) و حجم‌ها به بایت (<code>limit_bytes</code> برابر 0 یعنی نامحدود). خطا همیشه به شکل <code>{\"error\": \"پیام\"}</code> با یکی از کدهای 400 (ورودی نامعتبر)، 401 (کلید نامعتبر)، 403، 404 (کلاینت پیدا نشد یا مال شما نیست) یا 429 برمی‌گردد. فیلد <code>warn</code> در پاسخ‌ها اگر پر باشد یعنی کلاینت ساخته/تغییر کرده ولی اعمالش روی یک اینباند خطا داشته.</p>")
    H.append("<h3>مرجع مسیرها</h3>")
    H.append(ep("GET", "/api/v1/me", "نقش کلید، سقف حجم/زمان و مصرف خودِ کلید (<code>key</code>) و برای کلید ادمین مصرف حساب ادمین (<code>account</code>) را نشان می‌دهد؛ برای چک کردن موجودی سهمیه‌ی ربات خوب است.",
                ex='curl -H "Authorization: Bearer $KEY" @@B@@/api/v1/me',
                resp='{"role": "admin", "key": {"name": "bot", "limit_bytes": 107374182400, "used_bytes": 52428800, "expiry": 1798000000, "state": "active", "clients": 12},\n "account": {"username": "bot", "limit_bytes": 1073741824000, "used_bytes": 52428800, "expiry": 0, "state": "active"}}'))
    H.append("<h3>گروه‌های اشتراک</h3><p>مدیر اصلی در منوی «گروه» اینباندها را مشخص می‌کند. در ساخت کلاینت فقط <code>group_id</code> را بدهید. لینک ساب ثابت است و با تازه‌سازی ساب، تغییرات گروه به اعضا می‌رسد. مدیریت خود گروه‌ها با کلید فروش مجاز نیست.</p>")
    H.append(ep("GET","/api/v1/groups","شناسهٔ گروه‌های قابل فروش را از اینجا بگیرید. اگر subscription_ids خالی است، آن گروه را برای فروش انتخاب نکنید. اینباندهای غیرفعال یا خارج از ساب در subscription_ids نمی‌آیند.",
                ex='curl -H "Authorization: Bearer $KEY" @@B@@/api/v1/groups',
                resp='{"groups":[{"id":7,"name":"اروپا","revision":1,"inbound_ids":[2,3],"active_ids":[2,3],"subscription_ids":[2,3]}]}'))
    H.append(ep("PUT","/api/v1/clients/{id}/group","تغییر گروه یک مشتری با حفظ توکن، اعتبار، مصرف و کلید اینباندهای مشترک. اتصال‌های خارج از گروه مقصد حذف می‌شوند. برای خروج با حفظ همهٔ اتصال‌های فعلی، مقدار null بفرستید.",
                params=[("group_id","شناسهٔ عددی گروه یا null")],
                ex='curl -X PUT @@B@@/api/v1/clients/12/group -H "Authorization: Bearer $KEY" -H "Content-Type: application/json" -d \'{"group_id":7}\''))
    H.append("<p>در پاسخ کلاینت، group_id و group_name برای عضویت مستقیم در گروه و مقدار null برای کاربر دستی برمی‌گردد. اگر وضعیت 202 و partial=true بود، تغییر ذخیره شده ولی همگام‌سازی کامل نشده است. سفارش را دوباره نسازید و warn را بررسی کنید.</p>")
    H.append(ep("GET", "/api/v1/inbounds", "اینباندهای فعال را می‌دهد تا id هر اینباند را برای ساخت کلاینت بدانید (id را یک‌بار بردارید و در ربات ثابت بگذارید).",
                ex='curl -H "Authorization: Bearer $KEY" @@B@@/api/v1/inbounds',
                resp='{"inbounds": [{"id": 1, "name": "wg0", "remark": "", "proto": "wg", "port": 51820, "node_id": 0, "up": true},\n  {"id": 2, "name": "vless-de", "remark": "آلمان", "proto": "vless", "port": 443, "node_id": 1, "up": true},\n  {"id": 3, "name": "trojan-nl", "remark": "هلند", "proto": "trojan", "port": 443, "node_id": 2, "up": true}]}'))
    H.append(ep("POST", "/api/v1/clients", "یک کلاینت (یا چند تا) می‌سازد و همان لحظه کانفیگ را روی اینباندهای انتخاب‌شده اعمال می‌کند. اصلی‌ترین مسیر برای فروش.",
                params=[("name", "نام کلاینت (الزامی)؛ مثلاً <code>tg12345-1001</code>"),
                        ("group_id", "شناسهٔ گروه اشتراک، مثلاً <code>7</code>. به‌تنهایی بفرستید."),
                        ("inbounds", "برای سازگاری با ربات‌های قدیمی، به‌جای group_id می‌توانید فهرست اتصال دستی بدهید. این کاربر از تغییرات گروه پیروی نمی‌کند."),
                        ("limit_gb", "حجم به گیگابایت؛ 0 یا نفرستادن = نامحدود"),
                        ("days", "اعتبار به روز، از همین الان؛ 0 یا نفرستادن = بدون انقضا. (یا به‌جایش <code>expiry</code> = Unix timestamp)"),
                        ("external_id", "شناسه‌ی سفارش شما (پیشنهاد قوی). اگر همین سفارش دوباره بیاید (مثلاً درگاه دوبار callback بزند) کلاینت تکراری ساخته نمی‌شود و همان قبلی با <code>existing: true</code> برمی‌گردد."),
                        ("note", "یادداشت دلخواه (مثلاً آیدی تلگرام خریدار)"),
                        ("reset_period", "<code>daily</code> / <code>weekly</code> / <code>monthly</code> برای ریست خودکار ترافیک؛ خالی = بدون ریست"),
                        ("max_users", "حداکثر کاربر هم‌زمان؛ 0 یا نفرستادن = نامحدود. مثلاً <code>1</code> یعنی فقط یک دستگاه/آی‌پی هم‌زمان (توضیح کامل در بخش «محدودیت کاربر هم‌زمان»)"),
                        ("count", "تعداد کلاینت (پیش‌فرض 1، حداکثر 200)؛ با <code>external_id</code> فقط 1")],
                ex='curl -X POST @@B@@/api/v1/clients \\\n  -H "Authorization: Bearer $KEY" -H "Content-Type: application/json" \\\n  -d \'{"name": "tg12345-1001", "limit_gb": 30, "days": 30, "group_id": 7, "external_id": "1001", "note": "tg:12345"}\'',
                resp='{"ok": true, "existing": false, "warn": "",\n "clients": [{"id": 12, "name": "tg12345-1001", "group_id": 7, "group_name": "اروپا", "state": "active", "enabled": 1,\n   "limit_bytes": 32212254720, "up_bytes": 0, "down_bytes": 0, "expiry": 1795000000,\n   "token": "Ab3xYz...", "sub_url": "@@B@@/sub/Ab3xYz...", "custom_sub_url": "", "ext_id": "1001", "max_users": 1,\n   "links": [{"inbound_id": 2, "ib_name": "vless-de", "proto": "vless", "vlink": "vless://..."},\n    {"inbound_id": 3, "ib_name": "trojan-nl", "proto": "trojan", "vlink": "trojan://..."}]}]}'))
    H.append(ep("GET", "/api/v1/clients", "لیست کلاینت‌ها (کلید ادمین فقط کلاینت‌های خودش را می‌بیند). برای نمایش وضعیت و مصرف به مشتری یا پیدا کردن کلاینت از روی سفارش.",
                params=[("external_id", "پیدا کردن کلاینت یک سفارش"), ("name", "نام دقیق"), ("token", "توکن داخل لینک اشتراک (مشتری لینکش را بفرستد، شما کلاینتش را پیدا کنید)"),
                        ("q", "جستجو در نام و یادداشت (مثلاً آیدی تلگرام)"), ("group_id","فیلتر شناسهٔ گروه"), ("limit / offset", "صفحه‌بندی؛ پیش‌فرض 50، حداکثر 200")],
                ex='curl -H "Authorization: Bearer $KEY" "@@B@@/api/v1/clients?q=tg:12345"',
                resp='{"total": 1, "clients": [ {…مثل بالا…} ]}'))
    H.append(ep("GET", "/api/v1/clients/{id}", "اطلاعات و مصرف یک کلاینت. مصرف = <code>up_bytes + down_bytes</code>. <code>state</code> یکی از: <code>active</code>، <code>expired</code> (زمان تمام)، <code>limit</code> (حجم تمام)، <code>disabled</code>، <code>admin</code> (سقف ادمین صاحبش تمام شده).",
                ex='curl -H "Authorization: Bearer $KEY" @@B@@/api/v1/clients/12'))
    H.append(ep("POST", "/api/v1/clients/{id}/renew", "تمدید و تغییر حجم/زمان (کم و زیاد). هر ترکیبی از گزینه‌های زیر را می‌توانید بدهید؛ اگر کلاینت به‌خاطر اتمام حجم/زمان قطع شده بود و بعد از تغییر دوباره معتبر شود، خودکار وصل می‌شود.",
                params=[("add_days", "به روز اضافه می‌کند؛ منفی = کم می‌کند. اگر اعتبار هنوز مانده، از انتهای همان حساب می‌شود وگرنه از الان"),
                        ("add_gb", "به سقف حجم اضافه می‌کند؛ منفی = کم می‌کند (کلاینت نامحدود با این گزینه محدود می‌شود)"),
                        ("limit_gb / days", "مقدار مطلق: سقف حجم را دقیقاً این عدد می‌گذارد (0 = نامحدود) و اعتبار را از همین الان این‌قدر روز می‌کند (0 = بدون انقضا)"),
                        ("max_users", "تغییر سقف کاربر هم‌زمان (0 = نامحدود)"),
                        ("reset_traffic", "<code>true</code> = مصرف را صفر می‌کند. تمدید ماهانه‌ی معمول: <code>{\"add_days\": 30, \"reset_traffic\": true}</code>")],
                ex='curl -X POST @@B@@/api/v1/clients/12/renew \\\n  -H "Authorization: Bearer $KEY" -H "Content-Type: application/json" \\\n  -d \'{"add_days": 30, "reset_traffic": true}\'',
                resp='{"ok": true, "warn": "", "client": {…کلاینت به‌روز…}}'))
    H.append(ep("POST", "/api/v1/clients/{id}/disable", "کلاینت را قطع می‌کند (قابل برگشت)."))
    H.append(ep("POST", "/api/v1/clients/{id}/enable", "کلاینت را دوباره وصل می‌کند؛ اگر حجم یا زمانش تمام شده باشد خطا می‌دهد و اول باید renew بزنید."))
    H.append(ep("POST", "/api/v1/clients/{id}/reset-traffic", "فقط مصرف را صفر می‌کند."))
    H.append(ep("POST", "/api/v1/clients/{id}/reset-token", "لینک اشتراک را عوض می‌کند و لینک قبلی از کار می‌افتد (وقتی مشتری لینکش را لو داده). لینک جدید را با GET همان کلاینت بخوانید."))
    H.append(ep("DELETE", "/api/v1/clients/{id}", "کلاینت را برای همیشه حذف می‌کند.",
                ex='curl -X DELETE -H "Authorization: Bearer $KEY" @@B@@/api/v1/clients/12'))
    H.append("<h3>لینک اشتراک (sub_url)</h3><p>همان <code>sub_url</code> را به مشتری بدهید. برنامه‌های کلاینت (V2Ray، Hiddify، Streisand، …) آن را به‌صورت اشتراک می‌خوانند و مرورگر یک صفحه‌ی زیبا با QR و آموزش نشان می‌دهد. پارامترهای اختیاری: <code>?format=raw</code> (لینک‌های خام)، <code>?format=json</code>، <code>?format=conf</code>، <code>?inbound=ID</code> (فقط یک اینباند). فایل تک‌تک: <code>/sub/&lt;token&gt;/&lt;inbound_id&gt;.conf</code> (یا <code>.ovpn</code>) و QR: <code>/sub/&lt;token&gt;/link.svg</code>. وقتی حجم/زمان کلاینت تمام شود لینک اشتراک 403 می‌دهد. نام هر کانفیگ داخل اپ کلاینت «داینامیک» است (مثلاً <code>🟢 آلمان | 12.3 GB | 20 روز</code>) و قالبش از «تنظیمات ← تنظیمات اشتراک» عوض می‌شود؛ مقدارها هر بار که اپ اشتراک را آپدیت کند تازه می‌شوند.</p>")
    H.append("<h3>ساب کاستوم (کانفیگ کامل JSON برای VLESS، Trojan و Shadowsocks)</h3><p>در تنظیمات اینباندهای Xray (تب «اتصال») گزینه‌ی «ساب کاستوم» هست. اگر روشن باشد، آن اینباند از ساب معمولی خارج می‌شود و کانفیگ هر کلاینت به‌صورت یک کانفیگ کامل Xray (مثل «Custom config» در v2rayNG؛ با پراکسی محلی socks روی 10808 و http روی 10809) در لینک جداگانه‌ی <code>/sub/&lt;token&gt;/custom</code> می‌آید؛ خروجی یک آرایه‌ی JSON است و هر عضو <code>remarks</code> دارد. این لینک در پاسخ کلاینت‌ها با کلید <code>custom_sub_url</code> و برای هسته‌های جدید با کلید <code>custom_sub_flat_url</code> برمی‌گردد (اگر کلاینت هیچ اینباند کاستومی نداشته باشد خالی است). هدرهای حجم/زمان (<code>Subscription-Userinfo</code>) مثل ساب معمولی هستند و با اتمام حجم/زمان، پاسخ 403 می‌شود.</p>")
    H.append("<h3>اینباند Shadowsocks</h3><p>پروتکل <code>ss</code> (Shadowsocks روی Xray) مثل VLESS قابل ساخت است و روی نودها هم کار می‌کند. متدها: <code>2022-blake3-aes-128-gcm</code> (پیشنهادی)، <code>2022-blake3-aes-256-gcm</code> و AEAD قدیمی (<code>aes-128-gcm</code>، <code>aes-256-gcm</code>، <code>chacha20-ietf-poly1305</code>، <code>xchacha20-ietf-poly1305</code>)؛ شبکه TCP، UDP یا هر دو. هر کلاینت کلید/رمز مخصوص خودش را دارد و در <code>links[].vlink</code> به‌صورت لینک <code>ss://</code> (فرمت SIP002 / SIP022) برمی‌گردد؛ مصرف، محدودیت حجم/زمان، <code>max_users</code>، نام داینامیک و ساب کاستوم دقیقاً مثل VLESS کار می‌کنند. در <code>GET /api/v1/inbounds</code> مقدار <code>proto</code> برابر <code>ss</code> است.</p>")
    H.append("<h3>اینباند Trojan</h3><p>پروتکل <code>trojan</code> (Trojan روی Xray) با همان تنظیمات ترنسپورت و امنیت VLESS ساخته می‌شود: TCP، WebSocket، gRPC، HTTPUpgrade، xHTTP و mKCP با امنیت TLS (پیش‌فرض)، Reality یا بدون امنیت (فقط پشت CDN)، به‌همراه SNI، ALPN، Fingerprint، Fallback، Sniffing و نود. Trojan فیلد flow و packetEncoding ندارد. هر کلاینت یک password تصادفی مخصوص خودش دارد که در <code>links[].vlink</code> به‌صورت لینک <code>trojan://</code> برمی‌گردد؛ مصرف، محدودیت حجم/زمان، <code>max_users</code>، نام داینامیک و ساب کاستوم دقیقاً مثل VLESS کار می‌کنند. در <code>GET /api/v1/inbounds</code> مقدار <code>proto</code> برابر <code>trojan</code> است.</p>")
    H.append("<h3>محدودیت کاربر هم‌زمان (max_users)</h3><p>مقدار <code>max_users</code> هر کلاینت (پیش‌فرض 0 = نامحدود) تعیین می‌کند چند نفر هم‌زمان می‌توانند با آن اشتراک وصل باشند. پنل هر ~5 ثانیه بررسی می‌کند و نفر اضافه را بلاک می‌کند؛ نفر(های) اول که قبلاً وصل بوده‌اند می‌مانند. رفتار هر پروتکل:</p><ul>"
             "<li><b>VLESS</b> (روی همین سرور و روی نودها): آی‌پی‌های آنلاین هر کاربر از Xray خوانده می‌شود و آی‌پی اضافه فقط برای همان کاربر بلاک می‌شود (اتصال‌های جدید رد می‌شوند). روی نودها تأخیر تشخیص تا ~15 ثانیه است.</li>"
             "<li><b>WireGuard / AmneziaWG</b>: وقتی یک کلید از دو آی‌پی استفاده شود، آی‌پی endpoint مدام بین دو مقدار جابه‌جا می‌شود؛ پنل این الگو را تشخیص می‌دهد و آی‌پی تازه‌وارد را با iptables روی پورت UDP همان اینباند حدود 60 ثانیه بلاک می‌کند (اگر آی‌پی با کلاینت دیگری مشترک باشد، مثلاً پشت یک NAT، بلاک نمی‌شود). جابه‌جایی ساده‌ی شبکه (وای‌فای ↔ دیتا) بلاک نمی‌شود.</li>"
             "<li><b>L2TP</b>: اگر نشست‌های PPP هم‌نام بیشتر از max_users شود، جدیدترین نشست‌ها قطع می‌شوند.</li>"
             "<li><b>OpenVPN</b>: هر حساب یک گواهی دارد و سرور برای هر حساب فقط یک نشست نگه می‌دارد (نشست جدید جای قبلی را می‌گیرد)؛ مقدار بزرگ‌تر از 1 پشتیبانی نمی‌شود.</li></ul>"
             "<p>ساخت و تغییر: <code>max_users</code> در <code>POST /api/v1/clients</code> و <code>POST /api/v1/clients/{id}/renew</code>؛ مقدار فعلی در پاسخ کلاینت‌ها هست.</p>")
    H.append("<h3>الگوی فروش خودکار (پیشنهادی)</h3><ol>"
             "<li>مشتری در ربات/سایت پلن را انتخاب می‌کند و به درگاه پرداخت می‌رود؛ برای هر سفارش یک شناسه‌ی یکتا (<code>order_id</code>) در دیتابیس خودتان بسازید.</li>"
             "<li>در callback درگاه، پرداخت را حتماً با verify خود درگاه تأیید کنید (به پارامترهای callback اعتماد نکنید).</li>"
             "<li>بعد از تأیید، <code>POST /api/v1/clients</code> را با <code>external_id = order_id</code> صدا بزنید و <code>sub_url</code> را به مشتری بدهید. چون <code>external_id</code> دارید، تکرار callback خطری ندارد.</li>"
             "<li>تمدید: همان کلاینت را با <code>renew</code> تمدید کنید (id کلاینت را کنار سفارش ذخیره کنید یا با <code>external_id</code> پیدا کنید).</li>"
             "<li>اگر شبکه یا پنل خطا داد، همان درخواست را با همان <code>external_id</code> دوباره بفرستید؛ نتیجه یکی است.</li></ol>")
    H.append("<h3>نمونه کد: کتابخانه‌ی کوچک پایتون</h3><p>همه‌ی نمونه‌های بعدی از همین فایل استفاده می‌کنند؛ آن را به‌صورت <code>panel.py</code> کنار ربات بگذارید (<code>pip install requests</code>).</p>")
    H.append(code(r"""
import requests

PANEL = "@@B@@"
KEY = "sp_XXXXXXXX"          # فقط روی سرور ربات؛ بهتر است از متغیر محیطی بخوانید
GROUP_ID = 7                 # شناسهٔ گروه محصول از /api/v1/groups را جایگزین کنید

_s = requests.Session()
_s.headers["Authorization"] = "Bearer " + KEY


def call(method, path, **kw):
    r = _s.request(method, PANEL + "/api/v1" + path, timeout=60, **kw)
    try:
        data = r.json()
    except ValueError:
        raise RuntimeError("پاسخ نامعتبر از پنل: %s" % r.text[:200])
    if r.status_code >= 400:
        raise RuntimeError(data.get("error", "خطا"))
    return data


def create_client(name, gb, days, order_id, note="", max_users=0):
    d = call("POST", "/clients", json={
        "name": name, "limit_gb": gb, "days": days, "group_id": GROUP_ID,
        "external_id": str(order_id), "note": note, "max_users": max_users})   # max_users: 0 = نامحدود
    return d["clients"][0]


def renew_client(client_id, days=30, gb=0):
    body = {"add_days": days, "reset_traffic": True}
    if gb:
        body["add_gb"] = gb
    return call("POST", "/clients/%d/renew" % client_id, json=body)["client"]


def find_by_token(token):
    d = call("GET", "/clients", params={"token": token})
    return d["clients"][0] if d["clients"] else None


def usage_text(c):
    used = (c["up_bytes"] + c["down_bytes"]) / 1024 ** 3
    total = "نامحدود" if not c["limit_bytes"] else "%.1f گیگ" % (c["limit_bytes"] / 1024 ** 3)
    return "وضعیت: %s\nمصرف: %.2f گیگ از %s" % (c["state"], used, total)
"""))
    H.append("<h3>نمونه کد: ربات تلگرام (python-telegram-bot نسخه 20 به بالا)</h3><p>ربات پلن‌ها را نشان می‌دهد و بعد از «تأیید پرداخت» سرویس را می‌سازد. تابع‌های <code>make_payment_link</code> و <code>payment_ok</code> را با درگاه خودتان پر کنید؛ بقیه آماده است.</p>")
    H.append(code(r"""
# pip install "python-telegram-bot>=20" requests
from telegram import Update, InlineKeyboardButton, InlineKeyboardMarkup
from telegram.ext import Application, CommandHandler, CallbackQueryHandler, ContextTypes
import panel                                   # فایل بالا

BOT_TOKEN = "123456:ABC..."
PLANS = {                                      # کد: (عنوان، گیگ، روز، قیمت)
    "p1": ("۳۰ گیگ - ۳۰ روزه", 30, 30, 150000),
    "p2": ("۱۰۰ گیگ - ۳۰ روزه", 100, 30, 350000),
}


def make_payment_link(user_id, plan, order_id):
    # اینجا سفارش را در دیتابیس خودتان ثبت کنید و لینک پرداخت درگاه را برگردانید
    return "https://pay.example.com/pay/%s" % order_id


def payment_ok(order_id):
    # اینجا با API درگاه (verify) چک کنید پرداخت واقعاً انجام شده؛ True / False
    return False


async def start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    kb = [[InlineKeyboardButton("%s — %s تومان" % (t, format(p, ",")), callback_data="buy:" + k)]
          for k, (t, gb, d, p) in PLANS.items()]
    await update.message.reply_text("یک پلن انتخاب کنید:", reply_markup=InlineKeyboardMarkup(kb))


async def buy(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    plan = q.data.split(":")[1]
    order_id = "%d-%d" % (q.from_user.id, q.message.message_id)       # شناسه‌ی یکتای سفارش
    ctx.user_data["order"] = (order_id, plan)
    kb = [[InlineKeyboardButton("پرداخت کردم ✅", callback_data="paid")]]
    await q.message.reply_text("لینک پرداخت:\n" + make_payment_link(q.from_user.id, plan, order_id),
                               reply_markup=InlineKeyboardMarkup(kb))


async def paid(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    order = ctx.user_data.get("order")
    if not order or not payment_ok(order[0]):
        await q.message.reply_text("پرداخت هنوز تأیید نشده.")
        return
    order_id, plan = order
    title, gb, days, _ = PLANS[plan]
    c = panel.create_client("tg%d-%s" % (q.from_user.id, order_id), gb, days, order_id, note="tg:%d" % q.from_user.id)
    await q.message.reply_text("✅ سرویس شما آماده است\n%s\n\nلینک اشتراک (در برنامه‌ی V2Ray/Hiddify اضافه کنید):\n%s"
                               % (title, c["sub_url"]))


app = Application.builder().token(BOT_TOKEN).build()
app.add_handler(CommandHandler("start", start))
app.add_handler(CallbackQueryHandler(buy, pattern="^buy:"))
app.add_handler(CallbackQueryHandler(paid, pattern="^paid$"))
app.run_polling()
"""))
    H.append("<h3>نمونه کد: وب‌هوک پرداخت برای سایت (Flask)</h3><p>برای سایت یا ربات‌هایی که درگاه خودش callback می‌زند. این نمونه بعد از تأیید پرداخت سرویس را می‌سازد و لینک را با Bot API تلگرام برای مشتری می‌فرستد (به <code>pip install flask requests</code> نیاز دارد).</p>")
    H.append(code(r"""
from flask import Flask, request
import requests, panel

app = Flask(__name__)
BOT_TOKEN = "123456:ABC..."


def gateway_verify(form):
    # با API درگاه تأیید کنید؛ True / False
    return False


def get_order(order_id):
    # از دیتابیس خودتان: dict(id=..., tg_id=..., gb=30, days=30)
    raise NotImplementedError


@app.post("/payment/callback")
def callback():
    order = get_order(request.form["order_id"])
    if not gateway_verify(request.form):
        return "fail", 400
    # external_id = شناسه‌ی سفارش → اگر درگاه چند بار callback بزند فقط یک کلاینت ساخته می‌شود
    c = panel.create_client("web-%s" % order["id"], order["gb"], order["days"], order["id"], note="web")
    requests.post("https://api.telegram.org/bot%s/sendMessage" % BOT_TOKEN,
                  json={"chat_id": order["tg_id"], "text": "✅ سرویس شما آماده است:\n" + c["sub_url"]}, timeout=20)
    return "ok"
"""))
    H.append("<h3>نمونه‌ی کوتاه Node.js و PHP</h3>")
    H.append(code(r"""
// Node 18+
const r = await fetch("@@B@@/api/v1/clients", {
  method: "POST",
  headers: { Authorization: "Bearer " + process.env.PANEL_KEY, "Content-Type": "application/json" },
  body: JSON.stringify({ name: "web-1001", limit_gb: 30, days: 30, group_id: 7, external_id: "1001" }),
});
const data = await r.json();
if (!r.ok) throw new Error(data.error);
console.log(data.clients[0].sub_url);
"""))
    H.append(code(r"""
<?php
$ch = curl_init("@@B@@/api/v1/clients");
curl_setopt_array($ch, [
  CURLOPT_POST => true, CURLOPT_RETURNTRANSFER => true,
  CURLOPT_HTTPHEADER => ["Authorization: Bearer " . getenv("PANEL_KEY"), "Content-Type: application/json"],
  CURLOPT_POSTFIELDS => json_encode(["name" => "web-1001", "limit_gb" => 30, "days" => 30, "group_id" => 7, "external_id" => "1001"]),
]);
$data = json_decode(curl_exec($ch), true);
echo $data["clients"][0]["sub_url"];
"""))
    H.append("<h3>نکات مهم</h3><ul>"
             "<li>سرور ربات/سایت باید به آدرس پنل دسترسی داشته باشد؛ اگر پنل پشت فایروال است، آی‌پی سرور ربات را در فایروال باز کنید.</li>"
             "<li>کلیدی که به ادمین وصل است فقط همان ادمین را می‌بیند: کلاینت‌هایی که با آن می‌سازید به نام همان ادمین ثبت می‌شوند و از سقف حجم/زمانش مصرف می‌کنند. اگر سقف ادمین تمام شود ساخت جدید خطا می‌دهد و کلاینت‌هایش هم قطع می‌شوند؛ از تب «ادمین‌ها» تمدیدش کنید.</li>"
             "<li>اگر حذف ادمین را بزنید، کلیدهای وصل‌شده به او هم حذف می‌شوند.</li>"
             "<li>ساخت کلاینت روی اینباند وایرگارد و OpenVPN و L2TP هم ممکن است؛ اما برای فروش، اینباندهای VLESS روی نودها معمولاً راحت‌ترین‌اند چون لینک ساب همه‌ی لوکیشن‌ها را در یک لینک جمع می‌کند.</li>"
             "<li>مسیرهای قدیمی‌تر <code>/api/clients/…</code> هم با کلید کار می‌کنند، ولی پایدارِ مستند <code>/api/v1</code> است.</li></ul>")
    return "".join(H)


@app.put("/api/settings")
@auth
def settings_save():
    d = body()
    u = str(d.get("public_url", "")).strip()
    if u and not re.fullmatch(r"https?://[^\s/]+(/\S*)?", u):
        raise Err("آدرس پنل باید با http:// یا https:// شروع شود")
    with transaction():
        set_setting("public_url", u)
        set_setting("sub_title", oneline(d.get("sub_title")) or "WireGuard")
        tgv = re.sub(r"^(https?://)?(t\.me/|telegram\.me/)?@?", "", str(d.get("sub_telegram", "")).strip()).strip("/")
        if tgv and not re.fullmatch(r"[A-Za-z0-9_]{3,64}", tgv):
            raise Err("آیدی تلگرام فقط شامل حرف انگلیسی، عدد و _ باشد (مثلاً sepiamDigee)")
        set_setting("sub_telegram", tgv)
        set_setting("update_interval", num(d.get("update_interval"), 12, 1, 720, "بازه آپدیت"))
        if "sub_remark" in d:
            set_setting("sub_remark", oneline(d.get("sub_remark"))[:120])      # خالی = نام ساده (کلاینت-اینباند)
    return jsonify(ok=True)


# ------------------------------ لینک ساب ------------------------------
def _skip_sub(iid):
    g.sub_skipped = getattr(g, "sub_skipped", 0) + 1
    event("inbound", iid, "sub_invalid", "warn")


def _validate_sub_link(c, ci, ib):
    if not ib:
        raise ValueError
    if is_mt(ib):
        mt_links(ib,ci["vuuid"])
        return
    fields = ("xcfg","pki") if is_vless(ib) else ("ovpn","pki") if is_ovpn(ib) else ("obf",)
    for field in fields:
        if ib[field] and not isinstance(json.loads(ib[field]),dict):
            raise ValueError
    if is_vless(ib):
        if not ci["vuuid"]:
            raise ValueError
        if is_ss(ib) and xcfg_of(ib)["ss_method"].startswith("2022-") and not pki_of(ib).get("ss_key"):
            raise ValueError
    elif is_l2tp(ib):
        if not (ib["psk"] and ci["l2tp_user"] and ci["l2tp_pass"]):
            raise ValueError
    elif is_ovpn(ib):
        if not (ci["ovpn_crt"] and ci["ovpn_key"] and pki_of(ib).get("ca_crt")):
            raise ValueError
    elif not (ib["public_key"] and c["private_key"] and ci["ip4"]):
        raise ValueError


def sub_data(token):
    c = q("SELECT * FROM clients WHERE token=?", (token,), True) or abort(404)
    rows = q("""SELECT ci.*, ib.id AS ibid FROM client_inbound ci JOIN inbounds ib ON ib.id=ci.inbound_id
                WHERE ci.client_id=? AND ib.enabled=1 AND ib.exclude_sub=0 ORDER BY ib.id""", (c["id"],))
    out = []
    for ci in rows:
        ib = q("SELECT * FROM inbounds WHERE id=? AND enabled=1 AND exclude_sub=0", (ci["ibid"],), True)
        if ib:
            domains = xcfg_of(ib).get("arvan_hosts") if ib["proto"] in ("vless", "trojan") else ""
            if domains:
                for domain in domains.split(","):
                    out.append((ci, arvan_client(ib, domain)))
            else:
                out.append((ci, ib))
    return c, out


def _sub_values(c, items, render):
    result = []
    for ci, ib in items:
        try:
            _validate_sub_link(c, ci, ib)
            result.append(render(ci, ib))
        except Exception:
            _skip_sub(ib["id"])
    if items and not result:
        abort(503, description="Subscription entries temporarily unavailable")
    return result


def qr_svg(text):
    if not qrcode:
        abort(404)
    try:
        img = qrcode.make(text, image_factory=qrcode.image.svg.SvgPathImage, box_size=8, border=2)
    except qrcode.exceptions.DataOverflowError:
        raise Err("حجم کانفیگ برای QR زیاد است، از لینک اشتراک استفاده کنید")
    buf = io.BytesIO(); img.save(buf)
    return Response(buf.getvalue(), mimetype="image/svg+xml", headers={"Cache-Control": "no-store"})


def qr_data_uri(text):
    if not qrcode:
        return ""
    try:
        img = qrcode.make(text, image_factory=qrcode.image.svg.SvgPathImage, box_size=8, border=2)
        buf = io.BytesIO(); img.save(buf)
        return "data:image/svg+xml;base64," + base64.b64encode(buf.getvalue()).decode()
    except Exception:
        return ""


def fmt_b(n):
    n = float(n or 0)
    for u in ("B", "KB", "MB", "GB", "TB"):
        if n < 1024 or u == "TB":
            if u == "B":
                return f"{int(n)} B"
            return f"{n:.2f}".rstrip("0").rstrip(".") + f" {u}"
        n /= 1024


def g2j(gy, gm, gd):
    """میلادی به شمسی"""
    gdm = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334]
    if gy > 1600:
        jy = 979; gy -= 1600
    else:
        jy = 0; gy -= 621
    gy2 = gy + 1 if gm > 2 else gy
    days = 365 * gy + (gy2 + 3) // 4 - (gy2 + 99) // 100 + (gy2 + 399) // 400 - 80 + gd + gdm[gm - 1]
    jy += 33 * (days // 12053); days %= 12053
    jy += 4 * (days // 1461); days %= 1461
    if days > 365:
        jy += (days - 1) // 365; days = (days - 1) % 365
    if days < 186:
        jm = 1 + days // 31; jd = 1 + days % 31
    else:
        jm = 7 + (days - 186) // 30; jd = 1 + (days - 186) % 30
    return jy, jm, jd


def jalali_str(ts):
    lt = time.localtime(ts)
    jy, jm, jd = g2j(lt.tm_year, lt.tm_mon, lt.tm_mday)
    return f"{jy}/{jm:02d}/{jd:02d}", time.strftime("%H:%M", lt)


def ago_fa(ts):
    if not ts:
        return "هنوز متصل نشده‌اید"
    d = max(0, now() - ts)
    if d < 180:
        return "هم‌اکنون"
    if d < 3600:
        return f"{d // 60} دقیقه پیش"
    if d < 86400:
        return f"{d // 3600} ساعت پیش"
    return f"{d // 86400} روز پیش"


def tg_id():
    return re.sub(r"[^A-Za-z0-9_]", "", setting("sub_telegram", ""))


_IC = {
    "shield": '<path d="M12 3l7 3v5c0 5-3.2 8.4-7 10-3.8-1.6-7-5-7-10V6z"/><path d="M9 12l2 2 4-4"/>',
    "shieldx": '<path d="M12 3l7 3v5c0 5-3.2 8.4-7 10-3.8-1.6-7-5-7-10V6z"/><path d="M9.5 9.5l5 5M14.5 9.5l-5 5"/>',
    "signal": '<path d="M5 20v-4M10 20v-8M15 20V8M20 20V4"/>',
    "db": '<ellipse cx="12" cy="6" rx="7" ry="3"/><path d="M5 6v6c0 1.7 3.1 3 7 3s7-1.3 7-3V6M5 12v6c0 1.7 3.1 3 7 3s7-1.3 7-3v-6"/>',
    "up": '<circle cx="12" cy="12" r="9"/><path d="M12 16V8M8.5 11.5L12 8l3.5 3.5"/>',
    "down": '<circle cx="12" cy="12" r="9"/><path d="M12 8v8M8.5 12.5L12 16l3.5-3.5"/>',
    "box": '<path d="M12 3l8 4.5v9L12 21l-8-4.5v-9z"/><path d="M4 7.5l8 4.5 8-4.5M12 12v9"/>',
    "cal": '<rect x="4" y="5" width="16" height="15" rx="3"/><path d="M8 3v4M16 3v4M4 10h16"/>',
    "clock": '<circle cx="12" cy="12" r="9"/><path d="M12 7v5l3 2"/>',
    "link": '<path d="M10 14a4 4 0 0 0 5.7 0l3-3a4 4 0 0 0-5.7-5.7l-1 1"/><path d="M14 10a4 4 0 0 0-5.7 0l-3 3A4 4 0 0 0 11 18.7l1-1"/>',
    "copy": '<rect x="8" y="8" width="12" height="12" rx="3"/><path d="M16 8V6a2 2 0 0 0-2-2H6a2 2 0 0 0-2 2v8a2 2 0 0 0 2 2h2"/>',
    "qr": '<rect x="4" y="4" width="6" height="6" rx="1"/><rect x="14" y="4" width="6" height="6" rx="1"/><rect x="4" y="14" width="6" height="6" rx="1"/><path d="M14 14h2v2h-2zM18 14h2v2M14 18h2v2M18 18h2v2"/>',
    "dl": '<path d="M12 4v11M7.5 11L12 15.5 16.5 11M5 20h14"/>',
    "plus": '<circle cx="12" cy="12" r="9"/><path d="M12 8v8M8 12h8"/>',
    "arrow": '<path d="M19 12H5M11 6l-6 6 6 6"/>',
    "file": '<path d="M14 3H7a2 2 0 0 0-2 2v14a2 2 0 0 0 2 2h10a2 2 0 0 0 2-2V8z"/><path d="M14 3v5h5M9 13h6M9 17h6"/>',
    "code": '<path d="M8 8l-4 4 4 4M16 8l4 4-4 4M13.5 6l-3 12"/>',
    "tg": '<path d="M21 4L3 11l6 2 2 6 3-4 5 3z"/>',
    "net": '<circle cx="12" cy="12" r="9"/><path d="M3 12h18M12 3c3 3 3 15 0 18M12 3c-3 3-3 15 0 18"/>',
}


def _ic(n):
    return ('<svg class="i" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" '
            f'stroke-linecap="round" stroke-linejoin="round">{_IC[n]}</svg>')


SUB_LOGO = ('<svg viewBox="0 0 64 64" width="46" height="46"><defs><linearGradient id="lg" x1="0" y1="0" x2="1" y2="1">'
            '<stop offset="0" stop-color="#7aa2ff"/><stop offset="1" stop-color="#6a3df0"/></linearGradient></defs>'
            '<path d="M32 4L8 14v16c0 15 10 25 24 30 14-5 24-15 24-30V14z" fill="url(#lg)"/>'
            '<path d="M45 19L21 30l8.5 3.2L33 44l5-8 7 2.2z" fill="#0b1330"/></svg>')

SUB_BG = ('<svg class="bgm" viewBox="0 0 560 340" preserveAspectRatio="xMidYMin slice" aria-hidden="true"><defs>'
          '<linearGradient id="sk" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="#141a46"/>'
          '<stop offset=".55" stop-color="#5a4686"/><stop offset=".82" stop-color="#e0805f" stop-opacity=".8"/>'
          '<stop offset="1" stop-color="#070d1c" stop-opacity="0"/></linearGradient>'
          '<radialGradient id="sn" cx=".5" cy=".5" r=".5"><stop offset="0" stop-color="#ffd9a0"/>'
          '<stop offset="1" stop-color="#ffb070" stop-opacity="0"/></radialGradient>'
          '<linearGradient id="fd" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="#070d1c" stop-opacity="0"/>'
          '<stop offset="1" stop-color="#070d1c"/></linearGradient></defs>'
          '<rect width="560" height="340" fill="url(#sk)"/><circle cx="430" cy="236" r="70" fill="url(#sn)"/>'
          '<path d="M0 250l60-52 40 30 70-80 60 70 50-40 70 66 55-50 60 62 40-34 55 52v96H0z" fill="#161b3f" opacity=".85"/>'
          '<path d="M0 290l80-46 60 38 80-62 70 58 70-48 80 60 60-44 60 50v94H0z" fill="#0c1230"/>'
          '<rect y="200" width="560" height="140" fill="url(#fd)"/></svg>')

UI_LICENSE = r"""Copyright 2015 The Vazirmatn Project Authors (https://github.com/rastikerdar/vazirmatn)

This Font Software is licensed under the SIL Open Font License, Version 1.1.
This license is copied below, and is also available with a FAQ at:
http://scripts.sil.org/OFL


-----------------------------------------------------------
SIL OPEN FONT LICENSE Version 1.1 - 26 February 2007
-----------------------------------------------------------

PREAMBLE
The goals of the Open Font License (OFL) are to stimulate worldwide
development of collaborative font projects, to support the font creation
efforts of academic and linguistic communities, and to provide a free and
open framework in which fonts may be shared and improved in partnership
with others.

The OFL allows the licensed fonts to be used, studied, modified and
redistributed freely as long as they are not sold by themselves. The
fonts, including any derivative works, can be bundled, embedded, 
redistributed and/or sold with any software provided that any reserved
names are not used by derivative works. The fonts and derivatives,
however, cannot be released under any other type of license. The
requirement for fonts to remain under this license does not apply
to any document created using the fonts or their derivatives.

DEFINITIONS
"Font Software" refers to the set of files released by the Copyright
Holder(s) under this license and clearly marked as such. This may
include source files, build scripts and documentation.

"Reserved Font Name" refers to any names specified as such after the
copyright statement(s).

"Original Version" refers to the collection of Font Software components as
distributed by the Copyright Holder(s).

"Modified Version" refers to any derivative made by adding to, deleting,
or substituting -- in part or in whole -- any of the components of the
Original Version, by changing formats or by porting the Font Software to a
new environment.

"Author" refers to any designer, engineer, programmer, technical
writer or other person who contributed to the Font Software.

PERMISSION & CONDITIONS
Permission is hereby granted, free of charge, to any person obtaining
a copy of the Font Software, to use, study, copy, merge, embed, modify,
redistribute, and sell modified and unmodified copies of the Font
Software, subject to the following conditions:

1) Neither the Font Software nor any of its individual components,
in Original or Modified Versions, may be sold by itself.

2) Original or Modified Versions of the Font Software may be bundled,
redistributed and/or sold with any software, provided that each copy
contains the above copyright notice and this license. These can be
included either as stand-alone text files, human-readable headers or
in the appropriate machine-readable metadata fields within text or
binary files as long as those fields can be easily viewed by the user.

3) No Modified Version of the Font Software may use the Reserved Font
Name(s) unless explicit written permission is granted by the corresponding
Copyright Holder. This restriction only applies to the primary font name as
presented to the users.

4) The name(s) of the Copyright Holder(s) or the Author(s) of the Font
Software shall not be used to promote, endorse or advertise any
Modified Version, except to acknowledge the contribution(s) of the
Copyright Holder(s) and the Author(s) or with their explicit written
permission.

5) The Font Software, modified or unmodified, in part or in whole,
must be distributed entirely under this license, and must not be
distributed under any other license. The requirement for fonts to
remain under this license does not apply to any document created
using the Font Software.

TERMINATION
This license becomes null and void if any of the above conditions are
not met.

DISCLAIMER
THE FONT SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND,
EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO ANY WARRANTIES OF
MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT
OF COPYRIGHT, PATENT, TRADEMARK, OR OTHER RIGHT. IN NO EVENT SHALL THE
COPYRIGHT HOLDER BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY,
INCLUDING ANY GENERAL, SPECIAL, INDIRECT, INCIDENTAL, OR CONSEQUENTIAL
DAMAGES, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
FROM, OUT OF THE USE OR INABILITY TO USE THE FONT SOFTWARE OR FROM
OTHER DEALINGS IN THE FONT SOFTWARE.

ISC License

Copyright (c) 2026 Lucide Icons and Contributors

Permission to use, copy, modify, and/or distribute this software for any
purpose with or without fee is hereby granted, provided that the above
copyright notice and this permission notice appear in all copies.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES
WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF
MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR
ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES
WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN
ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF
OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.

---

The following Lucide icons are derived from the Feather project:

airplay, alert-circle, alert-octagon, alert-triangle, aperture, arrow-down-circle, arrow-down-left, arrow-down-right, arrow-down, arrow-left-circle, arrow-left, arrow-right-circle, arrow-right, arrow-up-circle, arrow-up-left, arrow-up-right, arrow-up, at-sign, calendar, cast, check, chevron-down, chevron-left, chevron-right, chevron-up, chevrons-down, chevrons-left, chevrons-right, chevrons-up, circle, clipboard, clock, code, columns, command, compass, corner-down-left, corner-down-right, corner-left-down, corner-left-up, corner-right-down, corner-right-up, corner-up-left, corner-up-right, crosshair, database, divide-circle, divide-square, dollar-sign, download, external-link, feather, frown, hash, headphones, help-circle, info, italic, key, layout, life-buoy, link-2, link, loader, lock, log-in, log-out, maximize, meh, minimize, minimize-2, minus-circle, minus-square, minus, monitor, moon, more-horizontal, more-vertical, move, music, navigation-2, navigation, octagon, pause-circle, percent, plus-circle, plus-square, plus, power, radio, rss, search, server, share, shopping-bag, sidebar, smartphone, smile, square, table-2, tablet, target, terminal, trash-2, trash, triangle, tv, type, upload, x-circle, x-octagon, x-square, x, zoom-in, zoom-out

The MIT License (MIT) (for the icons listed above)

Copyright (c) 2013-present Cole Bemis

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
"""
FONT_CSS = r"""@font-face{font-family:Vazirmatn;src:url(data:font/woff2;base64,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) format("woff2");font-weight:100 900;font-display:swap}"""
SUB_CSS = r""":root{color-scheme:dark;--bg:#070d1c;--card:rgba(15,24,50,.74);--line:rgba(130,160,255,.16);--tx:#eaf0ff;--mut:#8fa0c4;--ac:#4f7cff;--ac2:#7a5cff;--ok:#34d399;--warn:#fbbf24;--bad:#f87171}
*{box-sizing:border-box;-webkit-tap-highlight-color:transparent}html{background:var(--bg)}
body{margin:0;min-height:100vh;font:15px/1.7 Vazirmatn,Vazir,IRANSans,"Segoe UI",Tahoma,system-ui,sans-serif;color:var(--tx);position:relative;overflow-x:hidden;
background:radial-gradient(110% 50% at 50% 0,#1d2358 0,#0d1533 42%,var(--bg) 75%)}
.bgm{position:absolute;top:0;left:0;width:100%;height:340px;z-index:0;pointer-events:none}
.w{position:relative;z-index:1;max-width:580px;margin:0 auto;padding:24px 14px 36px}
.logo{display:flex;align-items:center;justify-content:center;gap:10px;direction:ltr;margin-top:8px}
.logo b{font:700 40px/1 "Segoe UI",system-ui,sans-serif;letter-spacing:-1.5px}.logo b span{color:#5b8cff}
.tag{text-align:center;color:#c3cdea;font-size:13px;letter-spacing:.6px;direction:ltr;margin-top:6px}
.hi{text-align:center;margin:34px 0 2px;font-size:19px;font-weight:800}
.hs{text-align:center;color:var(--mut);font-size:13px}
.who{display:flex;justify-content:center;margin-top:8px}.who span{background:rgba(79,124,255,.14);border:1px solid var(--line);border-radius:999px;padding:2px 14px;font-size:13px;color:#c9d6ff}
.card{background:var(--card);-webkit-backdrop-filter:blur(14px);backdrop-filter:blur(14px);border:1px solid var(--line);border-radius:20px;padding:16px;margin-top:14px;box-shadow:0 12px 40px rgba(0,0,0,.35)}
.i{width:20px;height:20px;flex:none}
.ct{display:flex;align-items:center;gap:8px;font-weight:700;margin-bottom:12px}.ct .i{color:#6f94ff}.ct em{margin-inline-start:auto;font-style:normal;font-size:12px;color:var(--mut);font-weight:400}
.stt{display:flex;align-items:center;gap:14px}
.sh{width:62px;height:62px;border-radius:50%;display:grid;place-items:center;flex:none;color:var(--ok);background:rgba(52,211,153,.1);border:2px solid rgba(52,211,153,.35);box-shadow:0 0 28px rgba(52,211,153,.18)}
.sh .i{width:32px;height:32px}.sh.bad{color:var(--bad);background:rgba(248,113,113,.1);border-color:rgba(248,113,113,.35);box-shadow:0 0 28px rgba(248,113,113,.18)}
.stt h3{margin:0;font-size:16px;display:flex;gap:8px;align-items:center;flex-wrap:wrap}.stt p{margin:2px 0 0;color:var(--mut);font-size:13px;line-height:1.6}
.bd{font-size:12px;font-weight:700;padding:1px 12px;border-radius:999px;background:rgba(52,211,153,.16);color:var(--ok)}.bd.bad{background:rgba(248,113,113,.16);color:var(--bad)}.bd.warn{background:rgba(251,191,36,.16);color:var(--warn)}
.sig{margin-inline-start:auto;width:42px;height:42px;border-radius:12px;display:grid;place-items:center;color:var(--ok);background:rgba(52,211,153,.08);flex:none}.sig.bad{color:var(--mut);background:rgba(143,160,196,.08)}
.bar{height:10px;border-radius:6px;background:rgba(120,150,255,.14);overflow:hidden}.bar i{display:block;height:100%;border-radius:6px;background:linear-gradient(90deg,#3b6cf6,#6f94ff);transition:width .8s}
.bar.w1 i{background:linear-gradient(90deg,#d99a06,#fbbf24)}.bar.w2 i{background:linear-gradient(90deg,#dc3b3b,#f87171)}.bar.inf i{opacity:.35;background:repeating-linear-gradient(135deg,#3b6cf6 0 10px,#5b86ff 10px 20px)}
.g3{display:grid;grid-template-columns:repeat(3,1fr);gap:8px;margin-top:14px}
.sc{min-width:0}.sc .v{display:flex;align-items:center;gap:6px;font-weight:700;font-size:15px;white-space:nowrap}.sc .v .i{color:#6f94ff;width:18px;height:18px}.sc small{display:block;color:var(--mut);font-size:12px;margin-top:0}
.ud{display:flex;justify-content:space-between;gap:8px;margin-top:12px;padding-top:10px;border-top:1px dashed var(--line);font-size:12.5px;color:var(--mut)}.ud b{color:var(--tx)}
.ex{display:flex;align-items:center;gap:12px}.exi{width:46px;height:46px;border-radius:14px;display:grid;place-items:center;background:rgba(79,124,255,.14);color:#8aa9ff;flex:none}.exi .i{width:24px;height:24px}
.ex h4{margin:0;font-size:15px}.ex p{margin:0;color:var(--mut);font-size:13.5px;direction:ltr;text-align:right;white-space:nowrap}
.dl{flex:none;margin-inline-start:auto;display:flex;align-items:center;gap:6px;background:rgba(79,124,255,.14);color:#9db6ff;border:1px solid var(--line);padding:4px 10px;border-radius:12px;font-size:12.5px;white-space:nowrap}.dl .i{width:16px;height:16px}.dl b{font-size:16px;color:#fff}
.dl.warn{color:var(--warn);background:rgba(251,191,36,.1)}.dl.bad{color:var(--bad);background:rgba(248,113,113,.1)}
.lk{display:flex;gap:8px;align-items:stretch}
.box{flex:1;min-width:0;direction:ltr;text-align:left;background:rgba(6,12,30,.7);border:1px solid var(--line);border-radius:12px;padding:10px 12px;font:12.5px/1.5 ui-monospace,Consolas,monospace;color:#cfe0ff;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;display:flex;align-items:center}
.btn{display:inline-flex;align-items:center;justify-content:center;gap:7px;border:1px solid var(--line);background:rgba(79,124,255,.12);color:#dbe5ff;border-radius:12px;padding:9px 14px;font:inherit;font-size:13.5px;cursor:pointer;text-decoration:none;white-space:nowrap;transition:.15s}
.btn:hover{background:rgba(79,124,255,.24)}.btn:active{transform:scale(.97)}.btn .i{width:18px;height:18px}
.btn.p{background:linear-gradient(90deg,#3b6cf6,#6f55f0);border-color:transparent;color:#fff;box-shadow:0 6px 20px rgba(79,100,255,.35)}.btn.p:hover{filter:brightness(1.1)}
.btn.sq{padding:9px 12px}.btn.big{width:100%;padding:13px 16px;font-size:15px;margin-top:12px;justify-content:space-between}
.apps{display:grid;grid-template-columns:repeat(5,1fr);gap:6px;margin-top:12px}
.app{display:flex;flex-direction:column;align-items:center;gap:5px;padding:10px 2px;border-radius:14px;border:1px solid var(--line);background:rgba(10,18,42,.6);color:#cfd9f5;text-decoration:none;font-size:11px;min-width:0;transition:.15s}
.app:hover{background:rgba(79,124,255,.16)}.app i{width:30px;height:30px;border-radius:9px;display:grid;place-items:center;font:700 14px/1 "Segoe UI",sans-serif;font-style:normal;color:#fff}
.qrb{display:none;margin-top:12px;text-align:center}.qrb.open{display:block}.qrb img{width:230px;max-width:100%;background:#fff;padding:12px;border-radius:16px;box-shadow:0 8px 30px rgba(0,0,0,.4)}.qrb small{display:block;color:var(--mut);margin-top:8px}
.ibh{display:flex;align-items:center;gap:10px;flex-wrap:wrap;margin-bottom:12px}.ibh h3{margin:0;font-size:16px}.ibh small{color:var(--mut)}
.tg2{font-size:11px;padding:0 10px;border-radius:999px;background:rgba(122,92,255,.18);color:#b9a8ff;border:1px solid rgba(122,92,255,.3)}
.inf2{display:grid;grid-template-columns:1fr 1fr;gap:8px;margin-bottom:12px}.inf2 div{background:rgba(6,12,30,.5);border:1px solid var(--line);border-radius:12px;padding:6px 10px;min-width:0}
.inf2 .cc{grid-column:1/-1}.inf2 .cl{cursor:pointer;position:relative;padding-inline-end:30px}.inf2 .cl .cpi{position:absolute;inset-inline-end:8px;top:50%;transform:translateY(-50%);opacity:.65}.inf2 .cl .cpi svg{width:15px;height:15px}.inf2 .cl:active{background:rgba(79,124,255,.18)}.inf2 small{display:block;color:var(--mut);font-size:11.5px;direction:ltr;text-align:left}.inf2 b{display:block;direction:ltr;text-align:left;font:600 12.5px ui-monospace,Consolas,monospace;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.acts{display:flex;gap:8px;flex-wrap:wrap}.acts .btn{flex:1 1 auto}
details{margin-top:12px;border:1px solid var(--line);border-radius:12px;background:rgba(6,12,30,.45)}details summary{cursor:pointer;padding:10px 12px;font-size:13.5px;color:#c9d6ff;display:flex;align-items:center;gap:8px;list-style:none}
details summary::-webkit-details-marker{display:none}details summary .i{width:18px;height:18px;color:#6f94ff}details summary:after{content:"";margin-inline-start:auto;width:8px;height:8px;border-inline-end:2px solid var(--mut);border-bottom:2px solid var(--mut);transform:rotate(45deg);transition:.2s}details[open] summary:after{transform:rotate(-135deg)}
pre{direction:ltr;text-align:left;margin:0;padding:12px;border-top:1px solid var(--line);color:#cfe0ff;font:12.5px/1.55 ui-monospace,Consolas,monospace;white-space:pre-wrap;word-break:break-all;max-height:300px;overflow:auto;user-select:all}
.dc{padding:0 12px 12px}.dc .btn{width:100%;margin-top:10px}
.warnb{margin-top:10px;font-size:12.5px;color:#fcd98a;background:rgba(251,191,36,.08);border:1px solid rgba(251,191,36,.22);border-radius:12px;padding:8px 12px}
.off{text-align:center;color:var(--mut)}.off p{margin:4px 0 0}
.ft{display:flex;align-items:center;justify-content:center;gap:12px;margin-top:26px;color:var(--mut);font-size:12px;text-decoration:none}
.ft .c{width:42px;height:42px;border-radius:50%;background:#2aa1e6;display:grid;place-items:center;color:#fff;flex:none}.ft .c .i{width:22px;height:22px;fill:#fff}
.ft b{display:block;color:var(--tx);font-size:16px;direction:ltr;text-align:right;font-weight:600}
.cr{text-align:center;color:#56648a;font-size:11px;margin-top:18px;direction:ltr}
#toast{position:fixed;left:50%;bottom:28px;transform:translate(-50%,30px);background:#1a2650;border:1px solid var(--line);color:#fff;padding:9px 20px;border-radius:999px;font-size:13.5px;opacity:0;pointer-events:none;transition:.25s;z-index:9}#toast.show{opacity:1;transform:translate(-50%,0)}
@media(max-width:400px){.logo b{font-size:34px}.g3{gap:4px}.sc .v{font-size:13.5px}.lk{flex-wrap:wrap}.lk .box{flex-basis:100%}.lk .btn{flex:1}}"""

SUB_JS = r"""function T(m){var t=document.getElementById('toast');t.textContent=m;t.className='show';clearTimeout(window._t);window._t=setTimeout(function(){t.className=''},1800)}
function cp(id){var t=document.getElementById(id).textContent;
if(navigator.clipboard&&window.isSecureContext){navigator.clipboard.writeText(t).then(function(){T('کپی شد ✓')},fb)}else fb();
function fb(){var a=document.createElement('textarea');a.value=t;a.style.position='fixed';a.style.opacity=0;document.body.appendChild(a);a.select();try{document.execCommand('copy');T('کپی شد ✓')}catch(e){T('کپی نشد؛ دستی انتخاب کنید')}a.remove()}}
function qt(id){document.getElementById(id).classList.toggle('open')}"""

_APPS = [("Hiddify", "H", "#3b82f6,#6366f1", "hiddify://import/{u}#{n}"),
         ("sing-box", "S", "#14b8a6,#0ea5e9", "sing-box://import-remote-profile?url={q}#{n}"),
         ("v2rayNG", "V", "#8b5cf6,#d946ef", "v2rayng://install-sub?url={q}&name={n}"),
         ("Streisand", "St", "#f59e0b,#ef4444", "streisand://import/{u}"),
         ("NekoBox", "N", "#ec4899,#f43f5e", "sn://subscription?url={q}&name={n}")]


SUB_JS += r''' 
function switchMode(){
 document.documentElement.classList.toggle('day');
 try{localStorage.setItem('sepi-sub-mode',document.documentElement.classList.contains('day')?'day':'night')}catch(e){}
}
try{if(localStorage.getItem('sepi-sub-mode')==='day')switchMode()}catch(e){}
'''
SUB_CSS += FONT_CSS + r"""
:root{--bg:#0a0f19;--card:#121a28;--line:#243043;--tx:#f2f5ff;--mut:#9eacc4;--ok:#35d4ad}
:root.day{color-scheme:light;--bg:#f2f5fb;--card:white;--line:#dae3f1;--tx:#15253f;--mut:#516683;--ok:#067f60;--bad:#b82240;--warn:#a56208}
body{background:var(--bg);font-family:Vazirmatn,Tahoma,sans-serif}
.s-head,.summary,.logo13{display:flex;align-items:center;justify-content:space-between}
.s-head{padding-bottom:17px;border-bottom:1px solid var(--line)}
.logo13{font:750 21px Arial;direction:ltr;letter-spacing:-.6px}
.logo13 svg{margin-right:7px;width:32px;height:34px}
.logo13 span{color:#548aff}
#tone{cursor:pointer;font:inherit;font-size:12px;padding:6px 13px;border-radius:10px;color:var(--mut);background:var(--card);border:1px solid var(--line)}
.summary{margin:22px 0 15px;gap:10px}
.summary h1{font-size:21px;margin:0;overflow-wrap:anywhere}
.summary .bd{flex:none}
.summary small{color:var(--mut)}
.card{border-radius:16px;box-shadow:none;padding:18px}
.btn.p,.bar i{background:#396ef6;box-shadow:none}
.box,.app,.btn:not(.p),.inf2 div,details,details summary,pre,.sc,.dl,.warnb,.tg2{color:var(--tx);background:color-mix(in srgb,var(--tx) 5%,var(--card))}
.app i{color:#fff}
.bd{color:var(--ok)}.bd.bad,.dl.bad{color:var(--bad)}
.day .sc .v,.day .inf2 b,.day .ct,.day .ud,.day .ud b,.day .ct em,.day .ex p,.day .warnb{color:var(--tx)}
.day .bar{background:var(--line)}
@media(max-width:450px){.card{padding:14px}.ex{gap:7px}.apps{grid-template-columns:repeat(auto-fit,minmax(66px,1fr))}.sc .v{font-size:13px}.dl{font-size:11px}}

.dl b,.ex .dl b{color:inherit}.sc{border-radius:8px;padding:5px}.day .bar i{background:#396ef6}.day .sc .v,.day .sc .v b{color:var(--tx)}
"""
SUB_MARK = '<div class="logo13"><svg width="36" height="38" viewBox="0 0 36 38"><path fill="#3f74ff" d="M1 7L18 0L35 7V19Q34 30 18 38Q5 31 2 23L12 23Q14 26 18 28Q23 25 25 21H9L1 15Z"/><path d="M8 12L17 8H29L25 14H13L26 19L22 23H7L10 18H17L8 15Z" fill="white"/></svg>Sepi<span>Panel</span></div>'


def sub_page(c, items, base):
    E = html.escape
    used = (c["up_bytes"] or 0) + (c["down_bytes"] or 0)
    lim = c["limit_bytes"] or 0
    st = client_state(c)
    tok = c["token"]
    sub = f"{base}/sub/{tok}"
    title = setting("sub_title", "WireGuard")
    tg = tg_id()
    active = st == "active"
    online = active and any(ci["last_hs"] and 0 <= now()-ci["last_hs"] < 180 for ci, ib in items)

    # --- وضعیت ---
    if active:
        badge, bcls = "فعال", ""
        msg = ("شما در حال حاضر به اینترنت متصل هستید." if online
               else f"اشتراک شما فعال است · آخرین اتصال: {ago_fa(c['last_seen'])}")
    else:
        badge, bcls = {"expired": ("منقضی شده", "bad"), "limit": ("حجم تمام شده", "bad")}.get(st, ("غیرفعال", "bad"))
        msg = {"expired": "مدت اشتراک شما به پایان رسیده است.",
               "limit": "حجم اشتراک شما تمام شده است."}.get(st, "اشتراک شما توسط مدیر غیرفعال شده است.")
    # --- حجم ---
    pct = min(100.0, used * 100 / lim) if lim else 0.0
    bc = "inf" if not lim else ("w2" if pct >= 90 else "w1" if pct >= 70 else "")
    left = max(0, lim - used) if lim else 0
    ltr = lambda s: f"<span dir='ltr'>{E(s)}</span>"
    def cell(cid, k, v, wide=False):      # خانهٔ اطلاعات با قابلیت کپی با یک لمس
        return (f"<div class='cl{' cc' if wide else ''}' onclick=\"cp('{cid}')\"><small>{E(k)} · لمس برای کپی</small>"
                f"<b id='{cid}'>{E(str(v))}</b><i class='cpi'>{_ic('copy')}</i></div>")
    ic_s = lambda n: _ic(n).replace('class="i"', 'class="i" style="width:14px;height:14px;vertical-align:-2px"')
    # --- انقضا ---
    if c["expiry"]:
        jd, jt = jalali_str(c["expiry"])
        days = -(-(c["expiry"] - now()) // 86400)
        if days <= 0:
            dchip, dcls = "منقضی شده", "bad"
        else:
            dchip, dcls = f"<b>{days}</b> روز مانده", ("bad" if days <= 3 else "warn" if days <= 7 else "")
        ex_html = f"<h4>تاریخ انقضا</h4><p>{jd} · {jt}</p>"
    else:
        dchip, dcls, ex_html = "بدون محدودیت زمانی", "", "<h4>تاریخ انقضا</h4><p style='direction:rtl'>نامحدود</p>"

    h = ["<!doctype html><html lang='fa' dir='rtl'><head><meta charset='utf-8'>",
         "<meta name='viewport' content='width=device-width,initial-scale=1,viewport-fit=cover'><meta name='theme-color' content='#070d1c'>",
         f"<title>{E(c['name'])} — SepiPanel</title><style>{SUB_CSS}</style></head><body><div class='w'>",
         f"<div class='s-head'>{SUB_MARK}<button id='tone' onclick='switchMode()'>تغییر تم</button></div>",
         f"<header class='summary'><div><small>{E(title)}</small><h1>اشتراک <bdi>{E(c['name'])}</bdi></h1></div>"
         f"<div class='bd {bcls}'>{badge}</div></header>",
         f"<section class='card'><div class='stt'><div class='sh {bcls}'>{_ic('shield' if active else 'shieldx')}</div>"
         f"<div><h3>وضعیت اتصال</h3><p>{E(msg)}</p></div>"
         f"<div class='sig {'' if online else 'bad'}'>{_ic('signal')}</div></div></section>",
         f"<section class='card'><div class='ct'>{_ic('db')}<span>حجم مصرفی</span><em dir='ltr'>{pct:.0f}%</em></div>"
         f"<div class='bar {bc}'><i style='width:{(pct if lim else 100):.1f}%'></i></div>"
         "<div class='g3'>"
         f"<div class='sc'><div class='v'>{_ic('box')}<b>{ltr(fmt_b(lim)) if lim else 'نامحدود'}</b></div><small>کل حجم</small></div>"
         f"<div class='sc'><div class='v'>{_ic('db')}<b>{ltr(fmt_b(left)) if lim else '∞'}</b></div><small>باقی مانده</small></div>"
         f"<div class='sc'><div class='v'>{_ic('up')}<b>{ltr(fmt_b(used))}</b></div><small>مصرف شده</small></div></div>"
         f"<div class='ud'><span>{ic_s('down')} دانلود: <b>{ltr(fmt_b(c['down_bytes']))}</b></span>"
         f"<span>{ic_s('up')} آپلود: <b>{ltr(fmt_b(c['up_bytes']))}</b></span></div></section>",
         f"<section class='card'><div class='ex'><div class='exi'>{_ic('cal')}</div><div>{ex_html}</div>"
         f"<div class='dl {dcls}'>{_ic('clock')}<span>{dchip}</span></div></div></section>"]

    if not active:
        h.append("<section class='card off'><b>برای تمدید یا فعال‌سازی با پشتیبانی در ارتباط باشید.</b>"
                 + (f"<p>تلگرام: <span dir='ltr'>@{E(tg)}</span></p>" if tg else "") + "</section>")
    else:
        if not items or any(not is_mt(ib) for ci,ib in items):
            # --- لینک ساب ---
            qs = qr_data_uri(sub)
            nm = quote(f"{title}-{c['name']}")
            apps = "".join(
                f"<a class='app' href='{E(a[3].format(u=sub, q=quote(sub, safe=''), n=nm))}'><i style='background:linear-gradient(135deg,{a[2]})'>{a[1]}</i>{a[0]}</a>"
                for a in _APPS)
            h.append(f"<section class='card'><div class='ct'>{_ic('link')}<span>اتصال به سرویس</span></div>"
                     f"<div class='lk'><div class='box' id='sl'>{E(sub)}</div>"
                     f"<button class='btn p' onclick=\"cp('sl')\">{_ic('copy')}کپی</button>"
                     + (f"<button class='btn sq' onclick=\"qt('qs')\" aria-label='QR'>{_ic('qr')}</button>" if qs else "")
                     + "</div>"
                     + (f"<div class='qrb' id='qs'><img src='{qs}' alt='QR'><small>با اپ کلاینت اسکن کنید تا اشتراک اضافه شود</small></div>" if qs else "")
                     + f"<div class='apps'>{apps}</div>"
                     f"<a class='btn p big' href='{E(_APPS[0][3].format(u=sub, q=quote(sub, safe=''), n=nm))}'>"
                     f"<span style='display:flex;gap:8px;align-items:center'>{_ic('plus')}افزودن به کلاینت</span>{_ic('arrow')}</a>"
                     "<div class='warnb' style='margin-top:12px'>این لینک را برای دیگران ارسال نکنید؛ با آن می‌توان از اشتراک شما استفاده کرد.</div></section>")
        # --- کانفیگ‌ها ---
        for i, (ci, ib) in enumerate(items):
            checkpoint = len(h)
            try:
                _validate_sub_link(c, ci, ib)
                if is_mt(ib):
                    info = mt_links(ib,ci["vuuid"])
                    qr = qr_data_uri(info["link"])
                    h.append(f"<section class='card'><div class='ibh'><h3>{E(ib['remark'] or ib['name'])}</h3><span class='tg2'>Telegram · MTProto</span></div>"
                             f"<div class='inf2'>{cell(f'mh{i}','Server',info['server'])}{cell(f'mp{i}','Port',str(info['port']))}</div>"
                             f"<div class='acts'><a class='btn p' rel='noreferrer' href='{E(info['uri'])}'>اتصال در تلگرام</a>"
                             f"<a class='btn' rel='noreferrer' href='{E(info['link'])}'>لینک وب</a>"
                             f"<button class='btn' onclick=\"cp('mt{i}')\">کپی لینک</button>"
                             + (f"<button class='btn' onclick=\"qt('q{i}')\">QR</button>" if qr else "")+"</div>"
                             + (f"<div class='qrb' id='q{i}'><img src='{qr}' alt='Telegram QR'></div>" if qr else "")
                             + f"<details><summary>لینک MTProto</summary><pre id='mt{i}'>{E(info['link'])}</pre></details></section>")
                    continue
                if is_ss(ib):
                    xo = xcfg_of(ib)
                    lk = ss_link(c, ci, ib)
                    qv = qr_data_uri(lk)
                    pw = (pki_of(ib).get("ss_key", "") + ":" + ci["vuuid"]) if xo["ss_method"].startswith("2022-") else ci["vuuid"]
                    cells = "".join(cell(f"v{i}_{j}", k, v, k == "Password") for j, (k, v) in enumerate(
                        (("Server", endpoint_str(ib)), ("Method", xo["ss_method"]), ("Password", pw))))
                    h.append(f"<section class='card'><div class='ibh'><h3>{E(ib['name'])}</h3><span class='tg2'>Shadowsocks</span>"
                             + (f"<small>{E(ib['remark'])}</small>" if ib["remark"] else "") + "</div>"
                             f"<div class='inf2'>{cells}</div><div class='acts'>"
                             f"<button class='btn p' onclick=\"cp('u{i}')\">{_ic('link')}کپی لینک کانفیگ</button>"
                             + (f"<button class='btn' onclick=\"qt('q{i}')\">{_ic('qr')}QR کد</button>" if qv else "")
                             + "</div>"
                             + (f"<div class='qrb' id='q{i}'><img src='{qv}' alt='QR'><small>در اپ v2rayNG / Hiddify / Streisand / Shadowrocket اسکن کنید</small></div>" if qv else "")
                             + f"<details><summary>{_ic('link')}لینک کانفیگ <span dir='ltr'>(ss://)</span></summary><pre id='u{i}'>{E(lk)}</pre></details></section>")
                    continue
                if is_vless(ib):
                    xo = xcfg_of(ib)
                    lk = vless_link(c, ci, ib)
                    qv = qr_data_uri(lk)
                    sn = _comma(xo["server_names"])[0] if xo["security"] == "reality" else (xo["sni"] or "")
                    trj = is_trojan(ib)
                    kind = "Trojan" if trj else "VLESS"
                    info = [("Server", endpoint_str(ib)), ("Transport", xo["transport"].upper()), ("Security", xo["security"].upper())]
                    if sn:
                        info.append(("SNI", sn))
                    if xo["flow"]:
                        info.append(("Flow", xo["flow"]))
                    info.append(("Password" if trj else "UUID", ci["vuuid"]))
                    cells = "".join(cell(f"v{i}_{j}", k, v, k in ("UUID", "Password")) for j, (k, v) in enumerate(info))
                    h.append(f"<section class='card'><div class='ibh'><h3>{E(ib['name'])}</h3><span class='tg2'>{kind}</span>"
                             + (f"<small>{E(ib['remark'])}</small>" if ib["remark"] else "") + "</div>"
                             f"<div class='inf2'>{cells}</div><div class='acts'>"
                             f"<button class='btn p' onclick=\"cp('u{i}')\">{_ic('link')}کپی لینک کانفیگ</button>"
                             + (f"<button class='btn' onclick=\"qt('q{i}')\">{_ic('qr')}QR کد</button>" if qv else "")
                             + "</div>"
                             + (f"<div class='qrb' id='q{i}'><img src='{qv}' alt='QR'><small>در اپ v2rayNG / Hiddify / Streisand / Shadowrocket اسکن کنید</small></div>" if qv else "")
                             + f"<details><summary>{_ic('link')}لینک کانفیگ <span dir='ltr'>({kind.lower()}://)</span></summary><pre id='u{i}'>{E(lk)}</pre></details></section>")
                    continue
                if is_ovpn(ib):
                    ov = ovpn_of(ib)
                    cells = "".join(cell(f"o{i}_{j}", k, v) for j, (k, v) in
                                    enumerate((("Server", endpoint_str(ib)), ("Transport", ov["transport"].upper()), ("Cipher", ov["cipher"]))))
                    h.append(f"<section class='card'><div class='ibh'><h3>{E(ib['name'])}</h3><span class='tg2'>OpenVPN</span>"
                             + (f"<small>{E(ib['remark'])}</small>" if ib["remark"] else "") + "</div>"
                             f"<div class='inf2'>{cells}</div><div class='acts'>"
                             f"<a class='btn p' href='/sub/{tok}/{ib['id']}.ovpn'>{_ic('dl')}فایل کانفیگ <span dir='ltr'>(.ovpn)</span></a>"
                             f"<button class='btn' onclick=\"cp('cf{i}')\">{_ic('copy')}کپی کانفیگ</button></div>"
                             f"<details><summary>{_ic('code')}متن کامل کانفیگ</summary><pre id='cf{i}'>{E(build_conf(c, ci, ib))}</pre></details>"
                             "<div class='warnb'>فایل .ovpn را در اپ OpenVPN Connect (اندروید/iOS/ویندوز/مک) یا بخش OpenVPN مودم/روتر وارد کنید.</div></section>")
                    continue
                if is_l2tp(ib):
                    li = l2tp_info(c, ci, ib)
                    cells = "".join(cell(f"l{i}{k}", lbl, li[k], True)
                                    for k, lbl in (("server", "Server"), ("username", "Username"), ("password", "Password"), ("psk", "IPsec Pre-shared key")))
                    allt = (f"Server: {li['server']}\nUsername: {li['username']}\nPassword: {li['password']}\nIPsec PSK: {li['psk']}")
                    h.append(f"<section class='card'><div class='ibh'><h3>{E(ib['name'])}</h3><span class='tg2'>L2TP/IPsec</span>"
                             + (f"<small>{E(ib['remark'])}</small>" if ib["remark"] else "") + "</div>"
                             f"<div class='inf2'>{cells}</div>"
                             f"<div class='acts'><button class='btn p' onclick=\"cp('la{i}')\">{_ic('copy')}کپی همهٔ اطلاعات</button></div>"
                             f"<pre id='la{i}' style='display:none'>{E(allt)}</pre>"
                             "<div class='warnb'>در مودم/روتر یا گوشی، نوع VPN را «L2TP/IPsec PSK» انتخاب کنید و مقادیر بالا را وارد کنید. "
                             "اپ خاص لازم نیست.</div></section>")
                    continue
                conf = build_conf(c, ci, ib)
                awg = is_awg(ib)
                uri = "" if awg else build_uri(c, ci, ib)
                addr, dns, mtu, ka, allowed = link_params(ci, ib)
                qc = qr_data_uri(conf)
                info = [("Endpoint", endpoint_str(ib)), ("IP", addr.split(",")[0].strip())]
                if dns:
                    info.append(("DNS", dns))
                if mtu:
                    info.append(("MTU", str(mtu)))
                cells = "".join(cell(f"w{i}_{j}", k, v) for j, (k, v) in enumerate(info))
                h.append(f"<section class='card'><div class='ibh'><h3>{E(ib['name'])}</h3>"
                         f"<span class='tg2'>{'AmneziaWG' if awg else 'WireGuard'}</span>"
                         + (f"<small>{E(ib['remark'])}</small>" if ib["remark"] else "") + "</div>"
                         f"<div class='inf2'>{cells}</div><div class='acts'>"
                         f"<a class='btn p' href='/sub/{tok}/{ib['id']}.conf'>{_ic('dl')}فایل کانفیگ <span dir='ltr'>(.conf)</span></a>"
                         f"<button class='btn' onclick=\"cp('cf{i}')\">{_ic('copy')}کپی کانفیگ</button>"
                         + (f"<button class='btn' onclick=\"cp('u{i}')\">{_ic('link')}کپی لینک کانفیگ</button>" if uri else "")
                         + (f"<button class='btn' onclick=\"qt('q{i}')\">{_ic('qr')}QR کد</button>" if qc else "")
                         + "</div>"
                         + (f"<div class='qrb' id='q{i}'><img src='{qc}' alt='QR'><small>در اپ WireGuard"
                            f"{' / AmneziaWG' if awg else ''} اسکن کنید</small></div>" if qc else "")
                         + (f"<details><summary>{_ic('link')}لینک کانفیگ <span dir='ltr'>(wireguard://)</span></summary><pre id='u{i}'>{E(uri)}</pre></details>" if uri else "")
                         + f"<details><summary>{_ic('code')}متن کامل کانفیگ</summary><pre id='cf{i}'>{E(conf)}</pre></details>"
                         + ("<div class='warnb'>این اینباند AmneziaWG است؛ فقط با اپ AmneziaWG (فایل .conf یا QR) کار می‌کند و در لینک ساب قرار نمی‌گیرد.</div>" if awg else "")
                         + "</section>")
            except Exception:
                del h[checkpoint:]
                _skip_sub(ib["id"])
        if getattr(g, "sub_skipped", 0):
            h.append("<div class='warnb'>بعضی کانفیگ‌ها موقتاً در دسترس نیستند. با مدیر تماس بگیرید.</div>")
        if not items:
            h.append("<section class='card off'>هنوز کانفیگی به اشتراک شما اضافه نشده است.</section>")

    if tg:
        h.append(f"<a class='ft' href='https://t.me/{E(tg)}' target='_blank' rel='noopener'><div class='c'>{_ic('tg')}</div>"
                 f"<div>کانال تلگرام ما را دنبال کنید<b>@{E(tg)}</b></div></a>")
    h.append(f"<div class='cr'>SepiPanel</div></div><div id='toast'></div><script>{SUB_JS}</script></body></html>")
    return "".join(h)


@app.get("/sub/<token>")
def sub(token):
    c, items = sub_data(token)
    fmt = request.args.get("format", "")
    ua = request.headers.get("User-Agent", "")
    if not fmt and "text/html" in request.headers.get("Accept", "") and "Mozilla" in ua:
        fmt = "html"
    if fmt == "html":
        return Response(sub_page(c, items, base_url()), mimetype="text/html")
    if client_state(c) != "active":
        return Response("subscription inactive", status=403, mimetype="text/plain")
    only = request.args.get("inbound")
    if only:
        items = [(ci, ib) for ci, ib in items if str(ib["id"]) == only]
    title = setting("sub_title", "WireGuard")
    hdr = {
        "Subscription-Userinfo": f"upload={c['up_bytes']}; download={c['down_bytes']}; total={c['limit_bytes']}; expire={c['expiry']}",
        "Profile-Update-Interval": setting("update_interval", "12"),
        "Profile-Web-Page-Url": f"{base_url()}/sub/{c['token']}?format=html",
        "Profile-Title": "base64:" + base64.b64encode(f"{title} - {c['name']}".encode()).decode(),
        "Cache-Control": "no-store"}
    if fmt == "conf":
        values = _sub_values(c, items, lambda ci, ib: f"# ===== {ib['name']} =====\n{build_conf(c, ci, ib)}")
        return Response("\n".join(values), mimetype="text/plain; charset=utf-8", headers=hdr)
    if fmt == "json":
        def entry(ci, ib):
            return dict(inbound=ib["name"], awg=is_awg(ib), proto=ib["proto"],
                        uri=None if is_awg(ib) or is_l2tp(ib) or is_ovpn(ib) else build_uri(c, ci, ib),
                        l2tp=l2tp_info(c, ci, ib) if is_l2tp(ib) else None, conf=build_conf(c, ci, ib))
        return Response(json.dumps(_sub_values(c, items, entry), ensure_ascii=False), mimetype="application/json", headers=hdr)
    telegram = [(ci,ib) for ci,ib in items if is_mt(ib)]
    if fmt=="telegram" or (telegram and len(telegram)==len(items)):
        urls = _sub_values(c,telegram,lambda ci,ib:mt_links(ib,ci["vuuid"])["link"])
        return Response("\n".join(urls),mimetype="text/plain",headers=hdr)
    selected = [(ci, ib) for ci, ib in items if not is_mt(ib) and not is_awg(ib) and not is_l2tp(ib) and not is_ovpn(ib) and not is_custom_sub(ib)]
    uris = "\n".join(_sub_values(c, selected, lambda ci, ib: build_uri(c, ci, ib)))
    if fmt == "raw":
        return Response(uris, mimetype="text/plain; charset=utf-8", headers=hdr)
    return Response(base64.b64encode(uris.encode()).decode(), mimetype="text/plain; charset=utf-8", headers=hdr)


@app.get("/sub/<token>/custom")
def sub_custom(token):
    """ساب کاستوم: آرایهٔ JSON از کانفیگ‌های کامل Xray برای اینباندهایی که «ساب کاستوم» روشن دارند"""
    c, items = sub_data(token)
    if client_state(c) != "active":
        return Response("subscription inactive", status=403, mimetype="text/plain")
    modern = request.args.get("format") == "flat"
    cfgs = _sub_values(c, [(ci, ib) for ci, ib in items if is_custom_sub(ib)],
                       lambda ci, ib: vless_client_config(c, ci, ib, modern))
    title = setting("sub_title", "WireGuard")
    hdr = {"Subscription-Userinfo": f"upload={c['up_bytes']}; download={c['down_bytes']}; total={c['limit_bytes']}; expire={c['expiry']}",
           "Profile-Update-Interval": setting("update_interval", "12"),
           "Profile-Title": "base64:" + base64.b64encode(f"{title} - {c['name']}".encode()).decode(),
           "Cache-Control": "no-store"}
    return Response(json.dumps(cfgs, ensure_ascii=False, indent=2), mimetype="application/json", headers=hdr)


def sub_one(token, iid):
    c, items = sub_data(token)
    if client_state(c) != "active":
        abort(403)
    for ci, ib in items:
        if ib["id"] == iid:
            if is_l2tp(ib):
                abort(404)      # L2TP فایل کانفیگ/QR ندارد
            _sub_values(c, [(ci, ib)], lambda link, inbound: build_conf(c, link, inbound))
            return c, ci, ib
    abort(404)


@app.get("/sub/<token>/<int:iid>.conf")
@app.get("/sub/<token>/<int:iid>.ovpn")
def sub_conf(token, iid):
    c, ci, ib = sub_one(token, iid)
    fn = re.sub(r"[^A-Za-z0-9_.\-]", "_", f"{ib['name']}-{c['id']}") + (".ovpn" if is_ovpn(ib) else ".txt" if is_vless(ib) or is_mt(ib) else ".conf")
    return Response(build_conf(c, ci, ib), mimetype="text/plain; charset=utf-8",
                    headers={"Content-Disposition": f'attachment; filename="{fn}"', "Cache-Control": "no-store"})


@app.get("/sub/<token>/<int:iid>.svg")
def sub_qr(token, iid):
    c, ci, ib = sub_one(token, iid)
    if is_ovpn(ib):
        abort(404)      # فایل OpenVPN برای QR بزرگ است
    if is_mt(ib):
        return qr_svg(mt_links(ib,ci["vuuid"])["link"])
    return qr_svg(vless_link(c, ci, ib) if is_vless(ib) else build_conf(c, ci, ib))


@app.get("/sub/<token>/link.svg")
def sub_link_qr(token):
    sub_data(token)
    return qr_svg(f"{base_url()}/sub/{token}")


@app.get("/")
def index():
    return Response(INDEX_HTML, mimetype="text/html")


# ------------------------------ رابط کاربری ------------------------------
INDEX_HTML = r"""<!doctype html><html lang="fa" dir="rtl"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>SepiPanel</title><meta name="color-scheme" content="dark">
<style>
:root{color-scheme:dark;--bg:#0a1120;--side:#0c1424;--card:#101a2e;--card2:#16233d;--field:#15213a;--ink:#e8eef9;--mut:#8b9cb8;--line:#1b2840;--acc:#2563eb;--acc2:#1d4ed8;--ok:#22c55e;--warn:#f59e0b;--bad:#ef4444;--off:#64748b;--pur:#a855f7;--sky:#3b82f6}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--ink);font:14.5px/1.7 Vazirmatn,IRANSans,Tahoma,"Segoe UI",sans-serif}
button,input,select,textarea{font:inherit;color:inherit}
a{color:#60a5fa}
::-webkit-scrollbar{width:8px;height:8px}::-webkit-scrollbar-thumb{background:#243453;border-radius:8px}
svg.ic{width:1em;height:1em;flex:none;stroke:currentColor;fill:none;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round}
/* ---- layout ---- */
.shell{display:grid;grid-template-columns:250px minmax(0,1fr);min-height:100vh}
.side{background:var(--side);border-inline-end:1px solid var(--line);position:sticky;top:0;height:100vh;overflow:auto}
.brand{height:66px;display:flex;align-items:center;gap:12px;padding:0 20px;border-bottom:1px solid var(--line)}
.brand .lg{width:38px;height:38px;border-radius:11px;background:rgba(37,99,235,.16);color:var(--sky);display:grid;place-items:center;font-size:22px}
.brand b{font-size:17px;display:block;line-height:1.3}.brand small{display:block;color:var(--mut);font-size:11.5px;line-height:1.3}
.nav{padding:18px 12px;display:flex;flex-direction:column;gap:6px}
.nav button{display:flex;align-items:center;gap:12px;background:none;border:0;color:#cbd5e8;padding:11px 14px;border-radius:10px;cursor:pointer;text-align:start;font-size:14.5px;transition:.15s}
.nav button .ic{font-size:19px}
.nav button:hover{background:var(--card)}
.stp{display:flex;gap:10px;align-items:flex-start;padding:7px 0;font-size:14px}.stp i{font-style:normal;width:20px;text-align:center;color:var(--mut)}.stp.ok i{color:var(--ok)}.stp.err i{color:var(--bad)}.stp.warn i{color:var(--warn)}.stp small{display:block;color:var(--mut);font-size:12px;white-space:pre-wrap;word-break:break-word}
.nav button.on{background:var(--acc);color:#fff;box-shadow:0 6px 20px rgba(37,99,235,.35)}
.main{min-width:0}
.tb{height:66px;display:flex;align-items:center;justify-content:space-between;gap:10px;padding:0 24px;border-bottom:1px solid var(--line);background:var(--side)}
.usr{display:flex;align-items:center;gap:10px}.usr b{display:block;font-size:14px;line-height:1.3}.usr small{display:flex;align-items:center;gap:5px;color:var(--mut);font-size:11.5px;line-height:1.3}
.usr small i{width:7px;height:7px;border-radius:50%;background:var(--ok)}
.av{width:40px;height:40px;border-radius:50%;background:linear-gradient(135deg,#1e3a6e,#2563eb);display:grid;place-items:center;font-size:20px;color:#dbe7ff}
.sm{font-size:12px}
.sbar{display:flex;align-items:center;gap:8px;flex-wrap:wrap;min-width:0}
.sp{display:inline-flex;align-items:center;gap:7px;height:32px;padding:0 13px;border-radius:999px;border:0;font:inherit;font-size:12.5px;color:var(--ink);background:linear-gradient(var(--card),var(--card)) padding-box,linear-gradient(135deg,rgba(37,99,235,.7),rgba(168,85,247,.55)) border-box;border:1px solid transparent;cursor:pointer;white-space:nowrap}
.sp b{font-weight:700;letter-spacing:.3px}.sp em{font-style:normal;direction:ltr;font-size:11.5px;color:var(--mut);background:rgba(255,255,255,.06);padding:1px 7px;border-radius:999px}
.sp .dot{width:8px;height:8px;border-radius:50%;background:var(--off);flex:none}
.sp.ok .dot{background:var(--ok);box-shadow:0 0 0 0 rgba(34,197,94,.6);animation:pls 2s infinite}.sp.wr .dot{background:var(--warn)}.sp.bd .dot{background:var(--bad)}
.sp.sm2{cursor:default}.sp .ic{width:15px;height:15px;fill:none;stroke:currentColor;stroke-width:2.4;stroke-linecap:round;stroke-linejoin:round}
.sp.upd{color:#fde68a;background:linear-gradient(rgba(245,158,11,.14),rgba(245,158,11,.14)) padding-box,linear-gradient(135deg,#f59e0b,#ef4444) border-box;animation:nudge 2.6s ease-in-out infinite}.sp.upd em{color:#fde68a;background:rgba(245,158,11,.2)}
@keyframes pls{70%{box-shadow:0 0 0 7px rgba(34,197,94,0)}100%{box-shadow:0 0 0 0 rgba(34,197,94,0)}}
@keyframes nudge{50%{transform:translateY(-2px)}}
.kv{display:grid;grid-template-columns:auto 1fr;gap:8px 18px;margin:10px 0;font-size:13.5px}.kv span{color:var(--mut)}
.updnote{margin:12px 0 6px}pre.cmd{background:var(--field);border:1px solid var(--line);border-radius:8px;padding:10px 12px;margin:6px 0 12px;user-select:all}
.wrap{max-width:1080px;margin:0 auto;padding:30px 24px 50px}
h1.pt{margin:0 0 2px;font-size:26px;line-height:1.5}p.ps{margin:0 0 24px;color:var(--mut);font-size:13.5px}
.stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(170px,1fr));gap:16px;margin-bottom:22px}
.st{background:var(--card);border:1px solid var(--line);border-radius:14px;padding:18px 20px}
.st .si{font-size:30px;display:block;line-height:1;margin-bottom:14px}
.st span.l{display:block;color:var(--mut);font-size:13.5px}.st b{font-size:26px;line-height:1.5}
.si.g{color:var(--ok)}.si.p{color:var(--pur)}.si.bl{color:var(--sky)}.si.o{color:var(--warn)}
.bar2{display:flex;justify-content:space-between;align-items:center;margin-bottom:14px;gap:8px;flex-wrap:wrap}
/* ---- buttons ---- */
button.p,.btn{display:inline-flex;align-items:center;justify-content:center;gap:8px;background:var(--acc);color:#fff;border:0;border-radius:9px;padding:9px 18px;cursor:pointer;text-decoration:none;font-size:14px;box-shadow:0 4px 14px rgba(37,99,235,.28);transition:.15s}
button.p:hover,.btn:hover{background:var(--acc2)}
button.s{background:var(--card2);border:1px solid var(--line);border-radius:8px;padding:5px 12px;cursor:pointer;font-size:13px;color:#d3def0;transition:.15s}
button.s:hover{border-color:var(--sky);color:#fff}button.s.d{color:#f87171}button.s.d:hover{border-color:var(--bad)}
button:disabled{opacity:.5;cursor:not-allowed}
/* ---- cards ---- */
.card{background:var(--card);border:1px solid var(--line);border-radius:14px;padding:18px 20px;margin-bottom:14px}
.card.up{border-inline-start:3px solid var(--acc)}
.ch{display:flex;align-items:center;gap:10px;font-weight:700;font-size:15px;margin-bottom:18px}.ch .ic{font-size:18px;color:var(--mut)}
.sgrid{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,380px),1fr));gap:16px;align-items:start}.sgrid .card{margin:0}
.row{display:flex;justify-content:space-between;align-items:center;gap:8px;flex-wrap:wrap}
.card h3{margin:0;font-size:16px}.card h3 small{color:var(--mut);font-weight:400;margin-inline-start:6px;font-size:12.5px}
.meta{display:grid;grid-template-columns:repeat(auto-fill,minmax(210px,1fr));gap:3px 14px;margin:10px 0;color:var(--mut);font-size:13px}
.meta b{color:var(--ink);font-weight:600;direction:ltr;unicode-bidi:embed}
.acts{display:flex;gap:8px;flex-wrap:wrap;margin-top:10px}
.b{font-size:12px;padding:1px 11px;border-radius:12px;color:#cbd5e1;background:rgba(100,116,139,.22);border:1px solid rgba(100,116,139,.35)}
.b.ok{color:#4ade80;background:rgba(34,197,94,.13);border-color:rgba(34,197,94,.35)}
.b.warn{color:#fbbf24;background:rgba(245,158,11,.13);border-color:rgba(245,158,11,.35)}
.b.bad{color:#f87171;background:rgba(239,68,68,.13);border-color:rgba(239,68,68,.35)}
.pg{height:6px;background:#1b2a47;border-radius:3px;overflow:hidden;margin:8px 0}.pg i{display:block;height:100%;background:linear-gradient(90deg,#2563eb,#60a5fa);border-radius:3px}
.tag{display:inline-block;background:var(--card2);border:1px solid var(--line);border-radius:6px;padding:0 8px;font-size:12.5px;margin:0 0 3px 4px;direction:ltr;color:#c3d1ea}
.dot{display:inline-block;width:8px;height:8px;border-radius:50%;background:var(--off);margin-inline-end:7px}.dot.on{background:var(--ok);box-shadow:0 0 0 3px rgba(34,197,94,.18)}
/* ---- forms ---- */
.fg{margin-bottom:12px}.fg label{display:block;font-size:13px;color:var(--mut);margin-bottom:4px}.fg small{display:block;color:var(--mut);font-size:12px;margin-top:3px;opacity:.85}
.fg input:not([type=checkbox]),.fg select,.fg textarea{width:100%;padding:9px 12px;border:1px solid var(--line);border-radius:9px;background:var(--field);color:var(--ink);direction:ltr;text-align:left;outline:0;transition:.15s}
.fg input:focus,.fg select:focus,.fg textarea:focus{border-color:var(--sky);box-shadow:0 0 0 3px rgba(59,130,246,.18)}
.fg input::placeholder,.fg textarea::placeholder{color:#55688a}
.fg select{appearance:none;-webkit-appearance:none;background-image:url("data:image/svg+xml;utf8,<svg xmlns='http://www.w3.org/2000/svg' width='12' height='8' viewBox='0 0 12 8'><path d='M1 1l5 5 5-5' fill='none' stroke='%238b9cb8' stroke-width='1.6' stroke-linecap='round'/></svg>");background-repeat:no-repeat;background-position:left 12px center;padding-left:32px}
.fg select option{background:#101a2e}
.fg textarea{min-height:62px;font-family:ui-monospace,Consolas,monospace;font-size:13px}
input[type=date]{color-scheme:dark}
input[type=checkbox]{appearance:none;-webkit-appearance:none;flex:none;width:42px;height:24px;border-radius:12px;background:#33415a;position:relative;cursor:pointer;transition:.2s;margin:0}
input[type=checkbox]::after{content:"";position:absolute;top:3px;inset-inline-start:21px;width:18px;height:18px;border-radius:50%;background:#e2e8f0;transition:.2s}
input[type=checkbox]:checked{background:var(--acc)}input[type=checkbox]:checked::after{inset-inline-start:3px;background:#fff}
.chk{display:flex!important;flex-direction:row-reverse;justify-content:space-between;align-items:center;gap:12px;color:var(--ink)!important;font-size:14px!important;margin-bottom:0!important;cursor:pointer}
.lk{border:1px solid var(--line);background:#0d172a;border-radius:11px;padding:10px 12px;margin-bottom:10px}
.lk details{margin-top:8px}.lk summary{cursor:pointer;color:var(--mut);font-size:13px}
.g2{display:grid;grid-template-columns:1fr 1fr;gap:0 12px;margin-top:8px}
pre.cf{direction:ltr;text-align:left;background:#0a1322;border:1px solid var(--line);color:#cfe0ff;border-radius:10px;padding:12px;overflow:auto;font:12.5px/1.5 ui-monospace,Consolas,monospace;white-space:pre-wrap;word-break:break-all}
/* ---- modal / toast / login ---- */
.ov{position:fixed;inset:0;background:rgba(3,8,18,.72);backdrop-filter:blur(4px);display:flex;align-items:flex-start;justify-content:center;overflow:auto;padding:24px 10px;z-index:9}
.md{background:var(--card);border:1px solid var(--line);border-radius:16px;max-width:660px;width:100%;padding:20px 22px;box-shadow:0 24px 60px rgba(0,0,0,.5)}
.md h2{margin:0 0 14px;font-size:18px}.md h4{margin:18px 0 8px;color:#60a5fa;font-size:14px;border-bottom:1px solid var(--line);padding-bottom:5px}
.mfoot{display:flex;gap:8px;justify-content:flex-end;margin-top:16px}
.tabs{display:flex;gap:4px;overflow-x:auto;border-bottom:1px solid var(--line);margin-bottom:14px;position:sticky;top:0;background:var(--card);padding-top:4px;z-index:2;scrollbar-width:thin}
.tb{background:none;border:0;border-bottom:2px solid transparent;color:var(--mut);padding:9px 14px;font:inherit;font-size:13.5px;cursor:pointer;white-space:nowrap}
.swl{display:flex!important;align-items:center;gap:12px;font-size:14px;color:var(--ink)!important}
input.sw{appearance:none;-webkit-appearance:none;flex:none;width:46px;height:26px;border-radius:13px;background:#3a4560;position:relative;cursor:pointer;transition:.2s;border:0}
input.sw::after{content:'';position:absolute;top:3px;inset-inline-start:3px;width:20px;height:20px;border-radius:50%;background:#fff;transition:.2s}
input.sw:checked{background:#4f7cff}input.sw:checked::after{inset-inline-start:23px}
.tb.on{color:#60a5fa;border-bottom-color:#60a5fa}.tp[hidden]{display:none}
.scan .srow{margin:8px 0}.scan .mut{color:var(--mut);font-size:12.5px;margin:6px 0}.scan h4{margin-top:4px}
.sr{display:flex;align-items:center;gap:10px;padding:7px 0;border-bottom:1px solid var(--line);flex-wrap:wrap}
.sr .d{direction:ltr;text-align:left;flex:1;min-width:150px;font-family:ui-monospace,Consolas,monospace;font-size:13px}.sr .ms{color:#34d399;font-weight:600;min-width:56px;direction:ltr}
#toast{position:fixed;bottom:18px;left:50%;transform:translateX(-50%);z-index:20;display:flex;flex-direction:column;gap:6px;align-items:center}
#toast div{background:#1a2742;border:1px solid #2a3b5e;color:#fff;padding:9px 16px;border-radius:10px;max-width:90vw;box-shadow:0 8px 24px rgba(0,0,0,.4)}#toast div.e{background:#3a1519;border-color:#7f1d1d}
.login{max-width:360px;margin:12vh auto;background:var(--card);border:1px solid var(--line);border-radius:16px;padding:26px;box-shadow:0 24px 60px rgba(0,0,0,.4)}
.login .lg2{width:52px;height:52px;border-radius:14px;background:rgba(37,99,235,.16);color:var(--sky);display:grid;place-items:center;font-size:28px;margin:0 auto 12px}
.login h1{margin:0 0 18px;font-size:20px;text-align:center}.login button.p{width:100%}
.empty{color:var(--mut);text-align:center;padding:36px 0;background:var(--card);border:1px dashed var(--line);border-radius:14px}
.mut{color:var(--mut)}img.qr{width:210px;max-width:100%;display:block;margin:10px auto;background:#fff;padding:10px;border-radius:12px}
.wrap.nosta .stats{display:none}
.sg4{display:grid;grid-template-columns:repeat(auto-fit,minmax(240px,1fr));gap:14px;margin-bottom:14px}
.sg2{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,400px),1fr));gap:14px;margin-bottom:14px}
.sg2 .card{margin:0}
.gc{display:flex;align-items:center;gap:14px;background:var(--card);border:1px solid var(--line);border-radius:14px;padding:14px 16px;min-width:0}
.gr{width:88px;height:88px;flex:none}.gt{fill:var(--ink);font:700 21px Tahoma,sans-serif}
.gc>div{min-width:0}.gc .gl{display:block;color:var(--mut);font-size:12.5px}.gc b{display:block;font-size:15px;direction:ltr;text-align:right}.gc small{display:block;color:var(--mut);font-size:12px;line-height:1.5}
.ch2{position:relative;margin:8px 0}.ch2 svg{width:100%;height:150px;display:block}.ch2 .mx{position:absolute;top:0;left:2px;font-size:11px;color:var(--mut)}
.seg{display:inline-flex;background:var(--field);border:1px solid var(--line);border-radius:9px;padding:2px}.seg button{background:none;border:0;padding:3px 12px;border-radius:7px;cursor:pointer;font-size:13px;color:var(--mut)}.seg button.on{background:var(--acc);color:#fff}
.pills{display:flex;gap:8px;flex-wrap:wrap;margin:8px 0 2px}.pl{font-size:13px;padding:2px 12px;border-radius:12px;direction:ltr}.pl.a{background:rgba(56,189,248,.14);color:#7dd3fc}.pl.b2{background:rgba(167,139,250,.14);color:#c4b5fd}
.trio{display:grid;grid-template-columns:repeat(3,1fr);gap:10px;border-top:1px solid var(--line);padding-top:10px;margin-top:6px}.trio small{display:block;color:var(--mut);font-size:12px}.trio b{font-size:15px;direction:ltr;display:block;text-align:right}
.split{display:flex;height:8px;border-radius:5px;overflow:hidden;background:#1b2a47;margin:8px 0}.split i{display:block;height:100%}
.kv{display:grid;grid-template-columns:repeat(auto-fit,minmax(130px,1fr));gap:10px}.kv div{background:var(--field);border:1px solid var(--line);border-radius:10px;padding:8px 12px}.kv small{display:block;color:var(--mut);font-size:12px}.kv b{font-size:15px;direction:ltr;display:block;text-align:right}
.ipl{display:flex;flex-wrap:wrap;gap:8px}.ipl span{background:var(--field);border:1px solid var(--line);border-radius:8px;padding:2px 10px;direction:ltr;font:12.5px ui-monospace,Consolas,monospace;transition:filter .2s}.ipl.hid span{filter:blur(6px);user-select:none}
.tl{display:flex;gap:8px;align-items:center;flex-wrap:wrap;flex:1;min-width:0}
.srch{flex:1;min-width:150px;max-width:340px;direction:rtl;text-align:right}
.cl{background:var(--card);border:1px solid var(--line);border-radius:12px;overflow:hidden}
.cr2{display:grid;grid-template-columns:minmax(0,1.5fr) minmax(0,1fr) minmax(0,1fr) auto;gap:6px 16px;align-items:center;padding:9px 14px;border-bottom:1px solid var(--line);border-inline-start:3px solid transparent;transition:background .15s}
.cr2:last-child{border-bottom:0}.cr2:hover{background:rgba(59,130,246,.05)}.cr2.on{border-inline-start-color:var(--acc)}
.cr2 .c1 b{display:flex;align-items:center;font-size:14px;line-height:1.5;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.cr2 small{display:block;color:var(--mut);font-size:12px;line-height:1.5;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.cr2 .nm{overflow:hidden;text-overflow:ellipsis;white-space:nowrap;min-width:0}
.own{flex:none;margin-inline-start:8px;font-size:11.5px;font-weight:400;padding:0 9px;border-radius:12px;color:#d8b4fe;background:rgba(168,85,247,.15);border:1px solid rgba(168,85,247,.4)}
.cr2 .tg{margin-top:2px;line-height:1.3}.cr2 .tag{font-size:11.5px;padding:0 6px;margin:0 0 2px 3px}
.cr2 .c2 .pg{margin:0 0 3px}.cr2 .c3{display:flex;flex-direction:column;align-items:flex-start;gap:2px}
.cr2 .acts{margin:0;gap:5px;flex-wrap:nowrap}.cr2 .acts .s{padding:3px 9px;font-size:12px;white-space:nowrap}
.pgr{display:flex;justify-content:space-between;align-items:center;gap:10px;flex-wrap:wrap;margin-top:12px}
.pgb{display:flex;gap:5px;flex-wrap:wrap;align-items:center}.pgb .s{min-width:32px;padding:4px 10px}.pgb .s.cur{background:var(--acc);border-color:var(--acc);color:#fff}
@media(max-width:1000px){.cr2{grid-template-columns:minmax(0,1fr) minmax(0,1fr)}.cr2 .c4{grid-column:1/-1}.cr2 .acts{flex-wrap:wrap}}
.fsel{background:var(--field);border:1px solid var(--line);border-radius:9px;padding:8px 12px;color:var(--ink);outline:0;max-width:60vw}
:focus-visible{outline:2px solid var(--sky);outline-offset:2px}
@media(max-width:860px){
 .shell{grid-template-columns:1fr}.side{position:static;height:auto;border-inline-end:0;border-bottom:1px solid var(--line)}
 .brand{height:56px}.nav{flex-direction:row;overflow-x:auto;padding:8px 10px}.nav button{white-space:nowrap;padding:9px 13px}
 .tb{height:56px;padding:0 14px}.sp{height:28px;padding:0 10px;font-size:11.5px}.sp.sm2{display:none}.sp.upd span{max-width:110px;overflow:hidden;text-overflow:ellipsis}.wrap{padding:20px 14px 40px}h1.pt{font-size:22px}}
@media(max-width:520px){.g2{grid-template-columns:1fr}}
.dk h3{margin:24px 0 8px;font-size:16px}.dk p,.dk li{line-height:1.9;font-size:14px}.dk ol,.dk ul{padding-right:22px;margin:6px 0}
.dk code{font-family:ui-monospace,Menlo,Consolas,monospace;font-size:12.5px}.dk p code,.dk li code,.dk td code{background:rgba(130,160,255,.13);padding:1px 6px;border-radius:5px;direction:ltr;unicode-bidi:embed}
.dk .cb{position:relative;margin:8px 0}.dk pre{direction:ltr;text-align:left;background:#050a16;border:1px solid var(--line);border-radius:10px;padding:12px;overflow:auto;line-height:1.6;margin:0}.dk .cp{position:absolute;top:6px;left:6px;z-index:1;opacity:.85}
.dk .ep{border:1px solid var(--line);border-radius:12px;padding:12px 14px;margin:12px 0;background:var(--card)}.dk .m{display:inline-block;min-width:54px;text-align:center;font-weight:700;border-radius:6px;padding:1px 8px;margin-left:8px;font-size:12px;direction:ltr}
.dk .m.get{background:rgba(52,211,153,.18);color:var(--ok)}.dk .m.post{background:rgba(79,124,255,.2);color:#8fb0ff}.dk .m.del{background:rgba(248,113,113,.18);color:var(--bad)}
.dk table{width:100%;border-collapse:collapse;font-size:13px;margin:6px 0}.dk td,.dk th{border-bottom:1px solid var(--line);padding:6px 8px;text-align:right;vertical-align:top}.dk th{color:var(--mut);font-weight:600}
.raw{border:0;background:none;margin:0;padding:0;color:inherit;cursor:pointer;line-height:inherit;text-align:inherit}
:root{--mut:#97a6bf;--line:#243043;--accent:#729fff;--ok:#3cdcb3}

.rail{width:222px;background:#101723;border-left:1px solid #1d2737;display:flex;flex-direction:column;height:100vh;padding:0 16px}
.stage{flex:1;min-width:0}
.surface{padding:25px 32px}
.mast,.rr,.logo13,.navitem,.profile,.version,.find,.muted,.add,.pill,.select13,.legend,.legend span,.uptime,.link,.name,.percent,.ping,.filter13,.tabs13,.quick,.quota span{display:flex;align-items:center;gap:10px}
.mast{height:73px;border-bottom:1px solid #1e2838;padding:0 32px;gap:24px;color:#b6c2d6}
.logo13{font-size:23px;letter-spacing:-.85px;font-weight:770;direction:ltr;gap:0;height:73px;justify-content:center}
.logo13 svg{margin-right:9px}
.logo13 span{color:#6696ff}
.group{font-size:12px;color:#8492ac;margin:31px 13px 11px}
.navitem{padding:0 15px;height:45px;margin:3px 0;color:#b3bfd5;font-size:14px;font-weight:500;gap:13px}
.sel{background:#1b3059;color:#80a9ff;border-radius:11px;font-weight:700}
.spacer{flex:1}
.profile{padding:21px 6px;border-top:1px solid var(--line);font-weight:600}
.profile small,.identity small{display:block;font-size:12px;color:var(--mut);font-weight:400;margin-top:3px}
.avatar,.initial{border-radius:50%;width:40px;height:40px;display:grid;place-items:center;background:#295cd6;color:white;font:650 16px Arial}
.profile svg,.version b,.uptime b,.use b{margin-right:auto}
.version{font-size:12px;color:var(--mut);padding:16px 6px}
.version svg,.ping svg{color:var(--ok)}
.version b{font-weight:500}
.find,.select13,.filtericon{border:1px solid var(--line);border-radius:10px;background:#111a29;height:39px;color:var(--mut);font-size:13px;padding:0 13px}
.find{width:334px}
kbd{margin-right:auto;border:1px solid #2b364b;font:11px Inter;border-radius:5px;padding:3px 6px;direction:ltr}
.muted{font-size:12px;color:var(--mut);gap:7px}
.sep{height:22px;width:1px;background:var(--line)}
.bell{position:relative;display:flex}
.bell.lit:after{content:'';width:7px;height:7px;background:#598bff;border:2px solid #0a0f19;position:absolute;top:-2px;right:0;border-radius:50%}
h1{font-size:25px;line-height:1.35;margin:0;font-weight:800}
.heading{margin-bottom:21px;gap:16px}
.add{background:#396ef6;border-radius:10px;color:white;padding:0 16px;height:41px;font-size:14px;font-weight:600;gap:6px;box-shadow:0 4px 15px #004aff21}
.pill{color:var(--col,var(--ok));background:color-mix(in srgb,currentColor 10%,transparent);border-radius:30px;padding:4px 11px;font-size:12px;font-weight:500;gap:7px;width:fit-content}
.pill:before{content:'';width:6px;height:6px;border-radius:50%;background:currentColor}
.pane{background:#121a28;border:1px solid #222e41;border-radius:17px;padding:21px;min-width:0}
.metrics,.pair,.clientgrid{display:grid;grid-template-columns:repeat(4,1fr);gap:16px}
.metric{padding:17px 20px;color:#c5d0e3;font-weight:550}
.tile,.filtericon{width:34px;height:34px;border-radius:10px;background:color-mix(in srgb,var(--c) 13%,transparent);color:var(--c);display:grid;place-items:center}
.nums{justify-content:space-between;margin:9px 0 6px;line-height:1.25}
.metric strong{font-size:32px;color:#f3f6ff;font-weight:750}
.metric strong small{font:600 16px Inter;color:#c6cfe3}
.foot{font-size:12px;color:var(--mut);font-weight:400}
.foot b{color:var(--c);font-weight:600}
.pair{grid-template-columns:1.95fr 1fr;margin:18px 0}
.title{font-size:16px;font-weight:700;min-height:32px}
.select13{font-weight:450;font-size:12px;background:#192334;border-color:#2a384e;color:#c9d4e7;height:32px;gap:12px}
.legend{margin:17px 0 20px;gap:28px;color:#aab8cc;font-size:13px}
.legend i{width:9px;height:9px;background:#608fff;border-radius:3px}
.legend span+span i{background:#35d4ad}
.legend b{color:#f2f6ff;font-weight:620;font-size:15px}
.legend small,.quota small{font-size:11px;color:var(--mut);font-weight:450}
.big{display:block;width:100%}
.server13{display:flex;flex-direction:column}
.server13 .title svg,.use svg,.uptime svg,.nrow>svg{color:var(--mut)}
.use{margin-top:23px;margin-bottom:11px;color:#cbd5e8;font-size:13px}
.use b{color:white}
.bar13{height:7px;background:#263246;border-radius:9px;overflow:hidden;direction:ltr}
.bar13 i{display:block;height:100%;border-radius:9px}
.uptime{margin-top:auto;font-size:13px;color:#a9b8d0;padding-top:17px;border-top:1px solid var(--line)}
.uptime b{color:#e3eaf9;font-weight:550}
.nodes{padding:0;overflow:hidden}
.nodes .title{padding:17px 22px}
.link{font-size:13px;color:var(--accent);font-weight:550}
.nrow{display:grid;grid-template-columns:1.6fr repeat(3,1fr) 1.3fr 24px;align-items:center;padding:0 22px;height:54px;border-top:1px solid #212c3e;font-size:13px;color:#dce5f3}
.nrow.th{height:38px;background:#161f2f;font-size:12px;color:#a2b0c8}
.name{font-weight:600}
.name small{font-size:11px;color:#8d9bb4;direction:ltr;font-weight:450}
.flag{display:inline-block;width:24px;height:16px;border-radius:3px;position:relative;overflow:hidden}
.flag i{position:absolute;inset:0 auto 0 6px;background:#2861af;width:5px}
.ping{justify-self:start;gap:5px;font-size:12px}
.percent .bar13{width:95px;height:6px}
.m,.dock{display:none}
@media(max-width:540px){
.rail,.desk{display:none}
.m{display:flex;align-items:center}
.mast{height:64px;padding:0 18px;gap:18px}
.logo13{font-size:19px;color:white;height:100%;letter-spacing:-.4px}
.logo13 svg{width:28px;margin-right:6px}
.avatar{width:31px;height:31px;justify-content:center;font-size:14px}
.surface{padding:18px 16px}
h1{font-size:21px}
.heading{gap:9px;margin-bottom:16px}
.pill{font-size:10.5px;padding:4px 8px;gap:5px}
.add{height:36px;padding:0 10px;font-size:12px;gap:4px}
.add svg{width:16px}
.metrics{grid-template-columns:1fr 1fr;gap:11px}
.pane{border-radius:15px;padding:15px}
.metric{padding:12px 13px;font-size:12.5px}
.tile{width:28px;height:28px;border-radius:8px}
.tile svg{width:16px}
.metric .rr{gap:8px}
.nums{margin:7px 0 3px}
.metric strong{font-size:25px}
.metric strong small{font-size:12px}
.spark{width:61px;height:32px}
.foot{font-size:11px}
.pair{display:flex;flex-direction:column;margin:13px 0;gap:13px}
.title{font-size:15px}
.select13{font-size:11px;height:30px;padding:0 9px}
.legend{gap:19px;font-size:12px;margin:14px 0 18px}
.legend span{gap:6px}
.legend b{font-size:13px}
.legend small{font-size:10px}
.server13 .use{margin:12px 0 7px}
.server13 .uptime{margin-top:19px}
.nodes{display:none}
.dock{display:flex;position:fixed;bottom:0;width:100%;height:74px;background:#111928;border-top:1px solid #26324a;align-items:center;justify-content:space-around;color:#8f9eb8;box-shadow:0 -8px 24px #0a0f1950;z-index:2}
.dock div{display:grid;justify-items:center;gap:5px;font-size:11px;font-weight:500}
.dock .active{color:#709fff}
.count{background:#1a2740;color:#a7bded;border-radius:7px;padding:2px 8px;font-size:12px}
.filter13 .find{height:42px;flex:1;border-radius:11px}
.filtericon{display:grid;width:42px;height:42px;color:#c1cbe2;background:#141e2e;padding:0}
.tabs13{gap:24px;color:#9bacbf;font-size:13px;margin:15px 0 12px;border-bottom:1px solid var(--line);padding-right:5px;font-weight:500}
.tabs13 span{padding:0 0 10px}
.tabs13{align-items:flex-start}
.tabs13 .picked{border-bottom:2px solid var(--accent);color:var(--accent);padding-inline:7px}
.clientgrid{grid-template-columns:1fr;gap:12px}
.client13{padding:15px 16px 0}
.initial{width:40px;height:40px;border-radius:13px;background:color-mix(in srgb,var(--c) 14%,transparent);color:var(--c)}
.identity{font-weight:600;text-align:left;direction:ltr;font-size:14px}
.identity small{font-size:11px;margin-top:5px}
.client13 svg{color:var(--mut)}
.quota{justify-content:space-between;font-size:12px;color:#c4d1e3;margin:15px 0 9px}
.quota b{color:#eff4ff;font-weight:600;font-size:13px}
.quota span{gap:6px}
.client13 .bar13{height:6px}
.quick{border-top:1px solid var(--line);margin-top:15px;height:44px;justify-content:space-evenly;font-size:12px;color:#c9d6ed;gap:0}
.quick svg:first-child{color:#74a3ff}
.quick i{background:var(--line);width:1px;height:15px;margin:0 6px}
}

:root{--bg:#0a0f19;--side:#101723;--card:#121a28;--card2:#192334;--field:#111a29;--line:#243043;--mut:#97a6bf;--ink:#f2f5ff;--accent:#729fff;--ok:#3cdcb3;--acc:#396ef6}
body{line-height:1.55;color:var(--ink);background:var(--bg)}
.studio{display:flex;min-height:100dvh}
.rail{position:sticky;top:0;overflow:auto;flex:none}
.stage{max-width:1560px;margin:auto;margin-top:0}
.rail,.mast,.pane,.dock,.find,.select13,.mast .find,.th{border-color:var(--line)}
.rail,.dock{background:var(--side)}
.pane{background:var(--card)}
.th,.select13,.bar13,.find,.count{background:var(--card2)}
.navitem,.mast,.name,.nrow,.metric,.select13,.quick,.quota,.uptime,.choice,.version,.tabs13,.use,.legend,.fg input::placeholder{color:var(--mut)}
.navitem{flex-shrink:0}
.navitem.sel,.navitem:hover,.choice:hover,.metric:hover{background:color-mix(in srgb,var(--accent) 12%,var(--card));color:var(--accent)}
.profile>button{margin-right:auto}
.profile>div,.identity,.name bdi,.choice{overflow:hidden;white-space:nowrap;text-overflow:ellipsis}
.profile>.avatar,.initial,.spacer,.pill,.raw svg{flex-shrink:0}
.pill{color:var(--col,var(--ok));line-height:1.65}
.profile{padding:14px 5px}
.rail .group{margin:16px 12px 9px}
.rail .logo13{height:72px;flex-shrink:0}
.logo13{color:var(--ink);white-space:nowrap}
.mast .m .logo13{color:var(--ink)}
.raw:hover{filter:brightness(1.1)}
.raw:active{transform:translateY(1px)}
.rr{flex-wrap:nowrap}
.rr strong,.use b,.uptime b,.identity,.quota b,.legend b,.name,.ping,.big text,.metric strong small{color:var(--ink)}
.rr strong{white-space:nowrap}
.muted,.mut,.nrow.th,.foot,.identity small,.legend small,.quota small,.profile small{color:var(--mut)}
.legend span{gap:7px}
.legend{flex-wrap:wrap}
.big text{font-size:10.4px;fill:var(--mut)}
.metric{text-align:start}
.metric .spark{max-width:41%}
.server13 .use{margin-top:19px}
.server13 .uptime{padding-top:14px}
.nrow{gap:7px;border-color:var(--line)}
.name{min-width:0}
.country{font:21px/1 'Noto Color Emoji','Apple Color Emoji','Segoe UI Emoji',sans-serif}
.nrow .ping{white-space:nowrap}
.choice{padding:13px 8px;border-radius:10px;display:flex;align-items:center;gap:10px;width:100%;text-align:start}
.mast button,.raw svg{vertical-align:middle}
input,textarea,select,button,.btn{font-family:inherit}
.signin{padding:18px;display:grid;place-items:center;min-height:100dvh;background:radial-gradient(ellipse at 50% 0%,#336cff1f,transparent 62%)}
.login{width:100%;max-width:410px;margin:0;padding:32px;position:relative;border-radius:22px;box-shadow:0 24px 60px #0002}
.login .logo13{height:auto;margin-bottom:24px;font-size:25px}
.login .themeButton{position:absolute;left:18px;top:17px;color:var(--mut)}
.login h1{font-size:17px;margin-bottom:24px}
.login .fg input{padding:13px;text-align:left}
.login .p{margin-top:6px;height:47px}
.clientgrid{grid-template-columns:repeat(auto-fit,minmax(min(325px,100%),1fr));gap:14px}
.filter13{flex-wrap:wrap}
.filter13 .find{flex:1;min-width:150px;max-width:540px;height:43px}
#cq{background:none;color:var(--ink);border:0;width:100%;min-width:0;outline:none}
.filter13 .find:focus-within{border-color:var(--accent)}
.tabs13{white-space:nowrap;overflow-x:auto;scrollbar-width:thin;gap:24px;font-size:13px;margin:15px 0 14px;border-bottom:1px solid var(--line);align-items:flex-start}
.tabs13 button{padding:0 2px 10px}
.tabs13 .picked{border-bottom:2px solid var(--accent);color:var(--accent)}
.client13{padding:16px 16px 0}
.client13 .rr{gap:8px}
.initial{position:relative;width:40px;height:40px;border-radius:13px;background:color-mix(in srgb,var(--c) 14%,transparent);color:var(--c)}
.initial.online:after{content:"";position:absolute;bottom:-2px;right:-2px;width:9px;height:9px;border:2px solid var(--card);border-radius:50%;background:var(--ok)}
.identity{text-align:left;direction:ltr;font-weight:650;font-size:14px;flex-shrink:1}
.identity small{font-size:11px;text-overflow:ellipsis;overflow:hidden}
.quota{justify-content:space-between;font-size:12px;margin:16px 0 9px}
.quota span{gap:6px}
.quota b{font-weight:600;font-size:13px}
.quick{border-top:1px solid var(--line);margin-top:15px;height:47px;justify-content:space-evenly;font-size:12px;gap:0}
.quick button{display:flex;align-items:center;gap:6px;height:100%;justify-content:center;flex:1}
.quick button:hover,.quick button:first-child{color:var(--accent)}
.quick i{background:var(--line);width:1px;height:16px}
.pick{flex:none;accent-color:var(--acc);width:18px;height:18px;margin:0}
.note13{margin-top:8px;font-size:12px;color:var(--mut);overflow-wrap:anywhere}
.listNames{max-height:120px;overflow:auto;overflow-wrap:anywhere}
.bulkbar{margin:12px 0}
.count{border-radius:8px;padding:2px 8px;color:var(--accent);font-size:13px}
:root[data-mode=light]{color-scheme:light;--bg:#f2f5fb;--side:#fff;--card:#fff;--card2:#edf2fa;--field:#f7faff;--line:#d9e2f0;--mut:#516683;--ink:#142440;--ok:#037d60;--accent:#245bd7;--warn:#a56208;--bad:#bc2743;--off:#8b99ae;--sky:#2761d7;--pur:#7551bf}
[data-mode=light] :is(.md,.login,.card,.pane){box-shadow:0 3px 13px #254b8408}
[data-mode=light] :is(button.s,.tag,.meta b,.st .l,.kv b,.fg label,.count,.gc b,.trio b,.seg button,.tbar button,.tb,.md .fg input,.md .fg select,.fsel,.gc .gl){color:var(--ink)}
[data-mode=light] :is(.b.ok,.stp.ok){color:var(--ok)}
[data-mode=light] :is(.b.err,.b.bad,.stp.err,button.d){color:var(--bad)}
[data-mode=light] :is(.b.warn,.stp.warn){color:var(--warn)}
[data-mode=light] :is(.pg,.seg,.gc,.ch2,.kv>div,.trio>div,.ipl span,.max,.pgb button){background:var(--card2)}
[data-mode=light] .dock{box-shadow:0 -5px 20px #15294309}
[data-mode=light] .logo13 span{color:var(--accent)}
[data-mode=light] .initial,[data-mode=light] .tile{color:var(--accent)}
[data-mode=light] .md,[data-mode=light] .md input,[data-mode=light] .md select{background:var(--card)}
[data-mode=light] .seg .on,[data-mode=light] .pgb .cur{background:var(--acc);color:white}
[data-mode=light] .dk pre{color:#edf4ff}
@media(max-width:1190px){
 .rail{width:192px;padding:0 10px}.surface{padding:20px}.metric{padding:14px}.rr strong{font-size:24px}.pair{grid-template-columns:1.7fr 1fr}.server13{padding:14px}.server13 .use{margin-top:12px}.nrow{grid-template-columns:1.35fr 1fr 1fr 1fr 1fr 22px}.percent .bar13{width:52px}
}
@media(max-width:960px){
 .rail,.desk{display:none!important}.m{display:flex;align-items:center}.mast{height:64px;gap:18px;padding:0 16px}
 .m .logo13{font-size:19px;height:60px}.m .logo13 svg{width:29px}
 .surface{padding:18px 16px calc(96px + env(safe-area-inset-bottom))}
 .dock{display:flex;position:fixed;bottom:0;right:0;left:0;width:100%;min-height:70px;height:auto;background:var(--side);border-top:1px solid var(--line);box-shadow:0 -8px 24px #0a0f1914;align-items:center;justify-content:space-around;color:var(--mut);z-index:5;padding-bottom:env(safe-area-inset-bottom)}
 .dock button{display:grid;justify-items:center;gap:4px;font-size:11px;height:65px;align-content:center;flex:1}
 .dock .active{color:var(--accent)}
 .nrow{grid-template-columns:1.5fr 1fr 1fr 20px;font-size:12px;padding:0 12px}.nrow .pill{font-size:10px;padding-inline:7px}
 .nodes{display:block}.nodes .title{padding:12px 15px}
 .server13{padding:15px}
 .choice{padding:14px}
}
@media(max-width:760px){
 .metrics{grid-template-columns:1fr 1fr;gap:11px}.pair{display:flex;flex-direction:column;margin:13px 0;gap:13px}
 .server13{display:grid;grid-template-columns:repeat(3,1fr);gap:9px 14px}
 .server13 .title{grid-column:1/-1;min-height:20px}
 .server13 .use{grid-row:2;gap:3px;font-size:11px;margin:7px 0 2px}
 .server13 .use svg{display:none}.server13 .uptime{display:none}
 .traffic{padding:15px}
 .heading h1{font-size:20px}.heading{gap:9px;margin-bottom:16px}
 .metric{padding:12px 13px;font-size:12px}.metric .rr{gap:6px}.rr strong{font-size:25px}.metric strong small{font-size:12px}
 .mast .brand{height:auto}
 .legend{gap:15px;font-size:12px}.legend b{font-size:13px}
 .big text{font-size:10px}
 .client13{padding:15px 14px 0}.filter13 .find{padding:0 9px;gap:5px}
 .filter13 button.s{font-size:12px;padding:8px 9px}
 .client13 .pill{padding:4px 8px;font-size:11px}
 .filter13 .fsel{width:100%;max-width:100%}
 .nrow .ping{font-size:11px}.ping svg{display:none}
 .nrow .name{gap:4px}.nrow .country{font-size:17px}
}
@media(max-width:380px){
 .surface{padding-inline:10px}.heading .pill{font-size:10px}.heading h1{font-size:18px}.add{padding-inline:7px}.rr strong{font-size:21px}.metric .spark{max-width:32%}
 .server13 .use{font-size:10px}.server13{gap:9px}.client13 .rr{gap:5px}.client13 .initial{width:31px;height:31px}.tabs13{gap:17px}
}

button.raw.m{background:transparent}
.tabs13{scrollbar-width:none}
.tabs13 button{flex-shrink:0}
@media(max-width:600px){.tabs13{display:grid;grid-template-columns:repeat(4,1fr);gap:8px;border:0}.tabs13 button,.tabs13 button.picked{border:0;padding:7px 3px;background:var(--card);border-radius:9px;font-size:12px}.tabs13 button.picked{background:var(--acc);color:white}}
.nrow.th{background:var(--card2)}
[data-mode=light] .group{color:var(--mut)}
[data-mode=light] .ch2 .mx,[data-mode=light] .md h4,[data-mode=light] .tag,[data-mode=light] .own,[data-mode=light] .tb.on{color:var(--accent)}
[data-mode=light] .gc .gr text{fill:var(--ink)}
[data-mode=light] .gc .gr circle:first-child{stroke:#d7e2f2}
[data-mode=light] .flag{box-shadow:0 0 0 1px var(--line)}
[data-mode=light] .raw:hover{filter:brightness(.94)}
[data-mode=light] .mast .bell:after{border-color:var(--bg)}
.rail .profile{overflow-wrap:anywhere}.profile>button{margin-right:auto}
@media(min-width:961px){.rail .navitem{flex-shrink:0}.metric .nums{gap:4px}}
@media(max-width:450px){.metric .spark{max-width:32%}.metric .nums{gap:3px}.metric .nums strong{font-size:clamp(19px,6.1vw,25px)}.stamp13{display:none}.add{white-space:nowrap}.nrow{padding-inline:10px;gap:4px}.nrow.th{font-size:11px}.client13 .rr{gap:5px}.quick{height:49px}.server13 .use{white-space:nowrap}}
.tabs13 button{text-align:center}.rail{scrollbar-width:thin}.nrow .ping{direction:ltr}.metric .rr strong{font-variant-numeric:tabular-nums}.raw:focus-visible{outline-offset:-2px}


.gpGrid{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(345px,100%),1fr));gap:15px}
.gpCard,.gpEmpty{padding:18px;min-width:0;overflow-wrap:anywhere}
.gpEmpty{text-align:center;padding:36px 22px}
.gpCard .rr{gap:12px;margin-bottom:12px}.gpCard .rr>bdi{font-size:17px;font-weight:700}
.gpIcon{display:grid;place-items:center;width:40px;height:40px;background:var(--field);color:var(--accent);border-radius:13px;flex-shrink:0}
.gpChips{display:flex;flex-wrap:wrap;gap:7px;margin:12px 0}
.gpChip{padding:4px 10px;border-radius:9px;border:1px solid var(--line);font-size:13px}
.gpChip small,.gpPick small{color:var(--mut);font-size:11px}
.gpPick{display:flex;align-items:center;gap:12px;padding:12px 4px;cursor:pointer;margin:0;border-bottom:1px solid var(--line);overflow-wrap:anywhere}
.gpPick input[type=checkbox]{appearance:auto;-webkit-appearance:checkbox;width:19px;height:19px;accent-color:var(--acc);flex-shrink:0}.gpPick input[type=checkbox]::after{display:none}.gpPick span{flex:1}
.gpPick span small{display:block}.gpPick:has(:checked){color:var(--accent)}
.gpList{max-height:37vh;overflow:auto}.gpList+.mut{margin-top:15px}
""" + FONT_CSS + r"""</style></head><body><div id="app"></div><div id="toast"></div>
<script>
const $=s=>document.querySelector(s);
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const fmtB=n=>{n=+n||0;const u=['B','KB','MB','GB','TB'];let i=0;while(n>=1024&&i<4){n/=1024;i++}return n.toFixed(i?2:0)+' '+u[i]};
const fmtD=t=>t?new Date(t*1000).toLocaleDateString('fa-IR'):'نامحدود';
const ago=t=>{if(!t)return 'هرگز';const s=Math.max(0,S.server.now-t+((Date.now()/1000)-S.local));if(s<90)return 'همین الان';if(s<3600)return Math.floor(s/60)+' دقیقه پیش';if(s<86400)return Math.floor(s/3600)+' ساعت پیش';return Math.floor(s/86400)+' روز پیش'};
const BASE=location.pathname.replace(/\/+$/,'');
let S=null,TAB='home',CF='all';
function toast(m,e){const d=document.createElement('div');d.textContent=m;if(e)d.className='e';$('#toast').appendChild(d);setTimeout(()=>d.remove(),e?7000:2500)}
async function api(p,m='GET',b){
 const ctrl=p==='/state'?new AbortController():null,timer=ctrl&&setTimeout(()=>ctrl.abort(),25000);
 try{
 const r=await fetch(BASE+'/api'+p,{signal:ctrl?ctrl.signal:undefined,method:m,headers:{'Content-Type':'application/json','X-Requested-With':'sepipanel'},body:b?JSON.stringify(b):undefined});
 if(r.status==401){showLogin();throw new Error('نیاز به ورود')}
 const d=await r.json().catch(()=>null);if(!r.ok){if(d?.rolled_back)await load();throw new Error(d?.error||r.statusText)}
 if(d===null)throw new Error('پاسخ پنل قابل خواندن نیست');return d
 }catch(e){if(e.name==='AbortError')throw new Error('مهلت دریافت وضعیت تمام شد');throw e}
 finally{if(timer)clearTimeout(timer)}}
async function act(fn,msg){try{const r=await fn();if(r&&r.warn)toast((r.partial?"اعمال ناقص · ":"")+r.warn,1);else if(msg)toast(msg);await load();return true}catch(e){toast(e.message,1);return false}}
function copy(t){if(navigator.clipboard&&isSecureContext)navigator.clipboard.writeText(t);else{const a=document.createElement('textarea');a.value=t;document.body.appendChild(a);a.select();document.execCommand('copy');a.remove()}toast('کپی شد')}
const IC={
 api:'<path d="m16 18 6-6-6-6M8 6l-6 6 6 6"/>',
 tun:'<path d="M3 20V11a9 9 0 0 1 18 0v9"/><path d="M7 20v-8a5 5 0 0 1 10 0v8M3 20h18"/>',
 users:'<path d="M16 21v-2a4 4 0 0 0-4-4H6a4 4 0 0 0-4 4v2"/><circle cx="9" cy="7" r="4"/><path d="M22 21v-2a4 4 0 0 0-3-3.87M16 3.13a4 4 0 0 1 0 7.75"/>',
 layers:'<path d="m12 2 10 5-10 5L2 7z"/><path d="m2 17 10 5 10-5M2 12l10 5 10-5"/>',
 settings:'<path d="M12.22 2h-.44a2 2 0 0 0-2 2v.18a2 2 0 0 1-1 1.73l-.43.25a2 2 0 0 1-2 0l-.15-.08a2 2 0 0 0-2.73.73l-.22.38a2 2 0 0 0 .73 2.73l.15.1a2 2 0 0 1 1 1.72v.51a2 2 0 0 1-1 1.74l-.15.09a2 2 0 0 0-.73 2.73l.22.38a2 2 0 0 0 2.73.73l.15-.08a2 2 0 0 1 2 0l.43.25a2 2 0 0 1 1 1.73V20a2 2 0 0 0 2 2h.44a2 2 0 0 0 2-2v-.18a2 2 0 0 1 1-1.73l.43-.25a2 2 0 0 1 2 0l.15.08a2 2 0 0 0 2.73-.73l.22-.39a2 2 0 0 0-.73-2.73l-.15-.08a2 2 0 0 1-1-1.74v-.5a2 2 0 0 1 1-1.74l.15-.09a2 2 0 0 0 .73-2.73l-.22-.38a2 2 0 0 0-2.73-.73l-.15.08a2 2 0 0 1-2 0l-.43-.25a2 2 0 0 1-1-1.73V4a2 2 0 0 0-2-2z"/><circle cx="12" cy="12" r="3"/>',
 logout:'<path d="M9 21H5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h4M16 17l5-5-5-5M21 12H9"/>',
 server:'<rect x="2" y="2" width="20" height="8" rx="2"/><rect x="2" y="14" width="20" height="8" rx="2"/><path d="M6 6h.01M6 18h.01"/>',
 pulse:'<path d="M22 12h-4l-3 9L9 3l-3 9H2"/>',
 db:'<ellipse cx="12" cy="5" rx="9" ry="3"/><path d="M3 5v14c0 1.7 4 3 9 3s9-1.3 9-3V5M3 12c0 1.7 4 3 9 3s9-1.3 9-3"/>',
 shield:'<path d="M12 22s8-4 8-10V5l-8-3-8 3v7c0 6 8 10 8 10z"/>',
 globe:'<circle cx="12" cy="12" r="10"/><path d="M2 12h20M12 2a15 15 0 0 1 0 20 15 15 0 0 1 0-20z"/>',
 link:'<path d="M10 13a5 5 0 0 0 7.54.54l3-3a5 5 0 0 0-7.07-7.07l-1.72 1.71M14 11a5 5 0 0 0-7.54-.54l-3 3a5 5 0 0 0 7.07 7.07l1.71-1.71"/>',
 info:'<circle cx="12" cy="12" r="10"/><path d="M12 16v-4M12 8h.01"/>',
 save:'<path d="M19 21H5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h11l5 5v11a2 2 0 0 1-2 2z"/><path d="M17 21v-8H7v8M7 3v5h8"/>',
 user:'<path d="M20 21v-2a4 4 0 0 0-4-4H8a4 4 0 0 0-4 4v2"/><circle cx="12" cy="7" r="4"/>',
 admin:'<path d="M12 22s8-4 8-10V5l-8-3-8 3v7c0 6 8 10 8 10z"/><circle cx="12" cy="10" r="2.2"/><path d="M8.2 16.2c.8-1.6 2.1-2.2 3.8-2.2s3 .6 3.8 2.2"/>'};
IC.tor='<circle cx="12" cy="12" r="9"/><circle cx="12" cy="12" r="5.5"/><circle cx="12" cy="12" r="2"/>';
const ic=n=>`<svg class="ic" viewBox="0 0 24 24" aria-hidden="true">${IC[n]||''}</svg>`;

const UI = {"layout-dashboard": "<rect width=\"7\" height=\"9\" x=\"3\" y=\"3\" rx=\"1\" />\n  <rect width=\"7\" height=\"5\" x=\"14\" y=\"3\" rx=\"1\" />\n  <rect width=\"7\" height=\"9\" x=\"14\" y=\"12\" rx=\"1\" />\n  <rect width=\"7\" height=\"5\" x=\"3\" y=\"16\" rx=\"1\" />", "users": "<path d=\"M14 22v-1a3 3 0 0 0-3-3H5a3 3 0 0 0-3 3v1\" />\n  <path d=\"M22 16v-1a3 3 0 0 0-3-3h-4\" />\n  <circle cx=\"16\" cy=\"5\" r=\"3\" />\n  <circle cx=\"8\" cy=\"11\" r=\"3\" />", "server": "<rect width=\"20\" height=\"8\" x=\"2\" y=\"2\" rx=\"2\" ry=\"2\" />\n  <rect width=\"20\" height=\"8\" x=\"2\" y=\"14\" rx=\"2\" ry=\"2\" />\n  <line x1=\"6\" x2=\"6.01\" y1=\"6\" y2=\"6\" />\n  <line x1=\"6\" x2=\"6.01\" y1=\"18\" y2=\"18\" />", "layers": "<path d=\"M12.83 2.18a2 2 0 0 0-1.66 0L2.6 6.08a1 1 0 0 0 0 1.83l8.58 3.91a2 2 0 0 0 1.66 0l8.58-3.9a1 1 0 0 0 0-1.83z\" />\n  <path d=\"M2 12a1 1 0 0 0 .58.91l8.6 3.91a2 2 0 0 0 1.65 0l8.58-3.9A1 1 0 0 0 22 12\" />\n  <path d=\"M2 17a1 1 0 0 0 .58.91l8.6 3.91a2 2 0 0 0 1.65 0l8.58-3.9A1 1 0 0 0 22 17\" />", "activity": "<path d=\"M22 12h-2.48a2 2 0 0 0-1.93 1.46l-2.35 8.36a.25.25 0 0 1-.48 0L9.24 2.18a.25.25 0 0 0-.48 0l-2.35 8.36A2 2 0 0 1 4.49 12H2\" />", "key-round": "<path d=\"M2.586 17.414A2 2 0 0 0 2 18.828V21a1 1 0 0 0 1 1h3a1 1 0 0 0 1-1v-1a1 1 0 0 1 1-1h1a1 1 0 0 0 1-1v-1a1 1 0 0 1 1-1h.172a2 2 0 0 0 1.414-.586l.814-.814a6.5 6.5 0 1 0-4-4z\" />\n  <circle cx=\"16.5\" cy=\"7.5\" r=\".5\" fill=\"currentColor\" />", "shield-check": "<path d=\"M20 13c0 5-3.5 7.5-7.66 8.95a1 1 0 0 1-.67-.01C7.5 20.5 4 18 4 13V6a1 1 0 0 1 1-1c2 0 4.5-1.2 6.24-2.72a1.17 1.17 0 0 1 1.52 0C14.51 3.81 17 5 19 5a1 1 0 0 1 1 1z\" />\n  <path d=\"m9 12 2 2 4-4\" />", "settings": "<path d=\"M9.671 4.136a2.34 2.34 0 0 1 4.659 0 2.34 2.34 0 0 0 3.319 1.915 2.34 2.34 0 0 1 2.33 4.033 2.34 2.34 0 0 0 0 3.831 2.34 2.34 0 0 1-2.33 4.033 2.34 2.34 0 0 0-3.319 1.915 2.34 2.34 0 0 1-4.659 0 2.34 2.34 0 0 0-3.32-1.915 2.34 2.34 0 0 1-2.33-4.033 2.34 2.34 0 0 0 0-3.831A2.34 2.34 0 0 1 6.35 6.051a2.34 2.34 0 0 0 3.319-1.915\" />\n  <circle cx=\"12\" cy=\"12\" r=\"3\" />", "globe": "<circle cx=\"12\" cy=\"12\" r=\"10\" />\n  <path d=\"M12 2a14.5 14.5 0 0 0 0 20 14.5 14.5 0 0 0 0-20\" />\n  <path d=\"M2 12h20\" />", "waypoints": "<path d=\"m10.586 5.414-5.172 5.172\" />\n  <path d=\"m18.586 13.414-5.172 5.172\" />\n  <path d=\"M6 12h12\" />\n  <circle cx=\"12\" cy=\"20\" r=\"2\" />\n  <circle cx=\"12\" cy=\"4\" r=\"2\" />\n  <circle cx=\"20\" cy=\"12\" r=\"2\" />\n  <circle cx=\"4\" cy=\"12\" r=\"2\" />", "radio": "<path d=\"M16.247 7.761a6 6 0 0 1 0 8.478\" />\n  <path d=\"M19.075 4.933a10 10 0 0 1 0 14.134\" />\n  <path d=\"M4.925 19.067a10 10 0 0 1 0-14.134\" />\n  <path d=\"M7.753 16.239a6 6 0 0 1 0-8.478\" />\n  <circle cx=\"12\" cy=\"12\" r=\"2\" />", "arrow-down-up": "<path d=\"m3 16 4 4 4-4\" />\n  <path d=\"M7 20V4\" />\n  <path d=\"m21 8-4-4-4 4\" />\n  <path d=\"M17 4v16\" />", "clock-3": "<circle cx=\"12\" cy=\"12\" r=\"10\" />\n  <path d=\"M12 6v6h4\" />", "plus": "<path d=\"M5 12h14\" />\n  <path d=\"M12 5v14\" />", "search": "<path d=\"m21 21-4.34-4.34\" />\n  <circle cx=\"11\" cy=\"11\" r=\"8\" />", "refresh-cw": "<path d=\"M3 12a9 9 0 0 1 9-9 9.75 9.75 0 0 1 6.74 2.74L21 8\" />\n  <path d=\"M21 3v5h-5\" />\n  <path d=\"M21 12a9 9 0 0 1-9 9 9.75 9.75 0 0 1-6.74-2.74L3 16\" />\n  <path d=\"M8 16H3v5\" />", "bell": "<path d=\"M10.268 21a2 2 0 0 0 3.464 0\" />\n  <path d=\"M3.262 15.326A1 1 0 0 0 4 17h16a1 1 0 0 0 .74-1.673C19.41 13.956 18 12.499 18 8A6 6 0 0 0 6 8c0 4.499-1.411 5.956-2.738 7.326\" />", "moon": "<path d=\"M20.985 12.486a9 9 0 1 1-9.473-9.472c.405-.022.617.46.402.803a6 6 0 0 0 8.268 8.268c.344-.215.825-.004.803.401\" />", "sun": "<circle cx=\"12\" cy=\"12\" r=\"4\" />\n  <path d=\"M12 2v2\" />\n  <path d=\"M12 20v2\" />\n  <path d=\"m4.93 4.93 1.41 1.41\" />\n  <path d=\"m17.66 17.66 1.41 1.41\" />\n  <path d=\"M2 12h2\" />\n  <path d=\"M20 12h2\" />\n  <path d=\"m6.34 17.66-1.41 1.41\" />\n  <path d=\"m19.07 4.93-1.41 1.41\" />", "circle-check": "<circle cx=\"12\" cy=\"12\" r=\"10\" />\n  <path d=\"m16 9-5.5 5.5L8 12\" />", "timer": "<line x1=\"10\" x2=\"14\" y1=\"2\" y2=\"2\" />\n  <line x1=\"12\" x2=\"15\" y1=\"14\" y2=\"11\" />\n  <circle cx=\"12\" cy=\"14\" r=\"8\" />", "cpu": "<path d=\"M12 20v2\" />\n  <path d=\"M12 2v2\" />\n  <path d=\"M17 20v2\" />\n  <path d=\"M17 2v2\" />\n  <path d=\"M2 12h2\" />\n  <path d=\"M2 17h2\" />\n  <path d=\"M2 7h2\" />\n  <path d=\"M20 12h2\" />\n  <path d=\"M20 17h2\" />\n  <path d=\"M20 7h2\" />\n  <path d=\"M7 20v2\" />\n  <path d=\"M7 2v2\" />\n  <rect x=\"4\" y=\"4\" width=\"16\" height=\"16\" rx=\"2\" />\n  <rect x=\"8\" y=\"8\" width=\"8\" height=\"8\" rx=\"1\" />", "memory-stick": "<path d=\"M12 12v-2\" />\n  <path d=\"M12 18v-2\" />\n  <path d=\"M16 12v-2\" />\n  <path d=\"M16 18v-2\" />\n  <path d=\"M2 11h1.5\" />\n  <path d=\"M20 18v-2\" />\n  <path d=\"M20.5 11H22\" />\n  <path d=\"M4 18v-2\" />\n  <path d=\"M8 12v-2\" />\n  <path d=\"M8 18v-2\" />\n  <rect x=\"2\" y=\"6\" width=\"20\" height=\"10\" rx=\"2\" />", "hard-drive": "<path d=\"M10 16h.01\" />\n  <path d=\"M2.212 11.577a2 2 0 0 0-.212.896V18a2 2 0 0 0 2 2h16a2 2 0 0 0 2-2v-5.527a2 2 0 0 0-.212-.896L18.55 5.11A2 2 0 0 0 16.76 4H7.24a2 2 0 0 0-1.79 1.11z\" />\n  <path d=\"M21.946 12.013H2.054\" />\n  <path d=\"M6 16h.01\" />", "arrow-left": "<path d=\"m12 19-7-7 7-7\" />\n  <path d=\"M19 12H5\" />", "ellipsis": "<circle cx=\"12\" cy=\"12\" r=\"1\" />\n  <circle cx=\"19\" cy=\"12\" r=\"1\" />\n  <circle cx=\"5\" cy=\"12\" r=\"1\" />", "ellipsis-vertical": "<circle cx=\"12\" cy=\"12\" r=\"1\" />\n  <circle cx=\"12\" cy=\"5\" r=\"1\" />\n  <circle cx=\"12\" cy=\"19\" r=\"1\" />", "link-2": "<path d=\"M9 17H7A5 5 0 0 1 7 7h2\" />\n  <path d=\"M15 7h2a5 5 0 1 1 0 10h-2\" />\n  <line x1=\"8\" x2=\"16\" y1=\"12\" y2=\"12\" />", "calendar-days": "<path d=\"M8 2v3\" />\n  <path d=\"M16 2v3\" />\n  <rect x=\"3\" y=\"3\" width=\"18\" height=\"18\" rx=\"2\" />\n  <path d=\"M3 9h18\" />\n  <path d=\"M8 13h.01\" />\n  <path d=\"M12 13h.01\" />\n  <path d=\"M16 13h.01\" />\n  <path d=\"M8 17h.01\" />\n  <path d=\"M12 17h.01\" />\n  <path d=\"M16 17h.01\" />", "calendar-plus": "<path d=\"M16 18h6\" />\n  <path d=\"M16 2v3\" />\n  <path d=\"M19 15v6\" />\n  <path d=\"M21 11.5V5a2 2 0 0 0-2-2H5a2 2 0 0 0-2 2v14a2 2 0 0 0 2 2h8.3\" />\n  <path d=\"M3 9h18\" />\n  <path d=\"M8 2v3\" />", "qr-code": "<rect width=\"5\" height=\"5\" x=\"3\" y=\"3\" rx=\"1\" />\n  <rect width=\"5\" height=\"5\" x=\"16\" y=\"3\" rx=\"1\" />\n  <rect width=\"5\" height=\"5\" x=\"3\" y=\"16\" rx=\"1\" />\n  <path d=\"M21 16h-3a2 2 0 0 0-2 2v3\" />\n  <path d=\"M21 21v.01\" />\n  <path d=\"M12 7v3a2 2 0 0 1-2 2H7\" />\n  <path d=\"M3 12h.01\" />\n  <path d=\"M12 3h.01\" />\n  <path d=\"M12 16v.01\" />\n  <path d=\"M16 12h1\" />\n  <path d=\"M21 12v.01\" />\n  <path d=\"M12 21v-1\" />", "chevron-left": "<path d=\"m15 18-6-6 6-6\" />", "log-out": "<path d=\"m16 17 5-5-5-5\" />\n  <path d=\"M21 12H9\" />\n  <path d=\"M9 21H5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h4\" />", "menu": "<path d=\"M4 5h16\" />\n  <path d=\"M4 12h16\" />\n  <path d=\"M4 19h16\" />", "chart-no-axes-column-increasing": "<path d=\"M5 21v-6\" />\n  <path d=\"M12 21V9\" />\n  <path d=\"M19 21V3\" />"};
const ico=(name,size=19)=>`<svg width="${size}" height="${size}" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">${UI[name]||''}</svg>`;
const mark=`<div class="logo13"><svg width="36" height="38" viewBox="0 0 36 38"><path fill="#3f74ff" d="M1 7L18 0L35 7V19Q34 30 18 38Q5 31 2 23L12 23Q14 26 18 28Q23 25 25 21H9L1 15Z"/><path d="M8 12L17 8H29L25 14H13L26 19L22 23H7L10 18H17L8 15Z" fill="white"/></svg>Sepi<span>Panel</span></div>`, fa=n=>Number(n).toLocaleString('fa-IR',{maximumFractionDigits:1});
const theme=()=>document.documentElement.dataset.mode==='light';
function toggleTheme(){
 document.documentElement.dataset.mode=theme()?'dark':'light';
 try{localStorage.setItem('sepi-mode',document.documentElement.dataset.mode)}catch(e){}
 document.querySelectorAll('.themeButton').forEach(b=>b.innerHTML=ico(theme()?'moon':'sun',21))
}
try{if(localStorage.getItem('sepi-mode')==='light')toggleTheme()}catch(e){}
const themeButton=()=>`<button class="themeButton raw" aria-label="تغییر تم" onclick="toggleTheme()">${ico(theme()?'moon':'sun',21)}</button>`;
let filterState='all',chosen=new Set(),selecting=false,period=1,board=null,boardSeq=0,sessionSeq=0,subOK=null;
let fetching=false;
function showLogin(){
 sessionSeq++;staStop();S=SY=board=APK=APD=TOR=TUN=null;clearTimeout(TORT);clearTimeout(TUNT);subOK=null;TAB='home';filterState=CF='all';CQ='';CP=1;chosen.clear();selecting=false;
 document.querySelectorAll('.ov').forEach(m=>m.remove());
 $('#app').innerHTML=`<div class="signin"><div class="login">${mark}${themeButton()}
 <h1>ورود به پنل مدیریت</h1>
 <form onsubmit="event.preventDefault();doLogin()"><div class="fg"><label for="lu">نام کاربری</label><input id="lu" autocomplete="username" required autofocus></div>
 <div class="fg"><label for="lp">رمز عبور</label><input id="lp" type="password" autocomplete="current-password" required></div>
 <button class="p" type="submit">ورود به پنل ${ico('arrow-left',17)}</button></form></div></div>`}
async function doLogin(){
 const b=$('.login button.p');if(!b||b.disabled)return;b.disabled=true;
 try{await api('/login','POST',{u:$('#lu').value,p:$('#lp').value});await load()}catch(e){toast(e.message,1)}finally{b.disabled=false}}
async function load(auto=false){
 if(auto&&fetching)return;
 const seq=++sessionSeq,sourceTab=TAB;fetching=true;
 try{
   const data=await api('/state');
   if(seq!==sessionSeq||auto&&(TAB!==sourceTab||selecting||$('.ov')||TAB==='set'||document.activeElement===$('#cq')))return;
   S=data;S.local=Date.now()/1000;
   if(!isA()&&TAB==='home')checkSub();
   render()
 }catch(e){
  if(seq!==sessionSeq||e.message==='نیاز به ورود')return;
  toast(e.message,1);
  if(!S&&!$('.login'))$('#app').innerHTML=`<div class="signin"><div class="login"><h1>دریافت وضعیت پنل ممکن نشد</h1><button class="p" onclick="load()">تلاش دوباره</button></div></div>`
 }finally{if(seq===sessionSeq||!S)fetching=false}}
async function checkSub(){
 const ctrl=new AbortController(),timer=setTimeout(()=>ctrl.abort(),6000);
 try{const r=await fetch('/sub/diagnostic-no-user',{cache:'no-store',signal:ctrl.signal,redirect:'error'});subOK=r.status===404&&r.headers.get('X-Sepi-Probe')==='ok'}
 catch(e){subOK=false}finally{clearTimeout(timer)}
 if($('#subStatus'))$('#subStatus').outerHTML=subStatus()}
function subStatus(){return `<button id="subStatus" title="آزمون مسیر ساب با توکن آزمایشی" class="raw pill" style="--col:${subOK===false?'var(--warn)':'var(--ok)'}" onclick="statusModal()">${subOK===null?'پنل فعال':subOK?'پنل و ساب فعال‌اند':'ساب پاسخ نداد'}</button>`}


const STL={active:['فعال','ok'],disabled:['غیرفعال',''],expired:['منقضی','bad'],limit:['اتمام حجم','bad'],admin:['غیرفعال (ادمین)','bad'],key:['غیرفعال (سقف کلید)','bad']};
UI.group17='<path d="M3 6a2 2 0 0 1 2-2h5l2 3h7a2 2 0 0 1 2 2v9a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2Z"/><path d="M8 12h8M8 16h5"/>';
const NAV=[['home','داشبورد','pulse',''],['sta','سلامت سیستم','pulse','وضعیت لحظه‌ای سرور و وایرگارد: CPU، رم، دیسک، سرعت شبکه و اتصال‌ها.'],['cli','کاربران','users','برای هر کلاینت یک گروه اشتراک انتخاب کنید.'],['inb','اینباندها','layers','هر اینباند یک اینترفیس وایرگارد است.'],['nod','نودها','server','نود = سرور جداگانه با لوکیشن خودش. اینباندهای VLESS روی هر نود ساخته می‌شوند و همه در یک لینک ساب جمع می‌شوند.'],['adm','ادمین‌ها','admin','ادمین‌ها فقط کلاینت می‌سازند و کلاینت‌های خودشان را مدیریت می‌کنند؛ برای هرکدام حجم و زمان تعیین کنید.'],['set','تنظیمات','settings','دامنه، پورت، حساب مدیر و تنظیمات اشتراک پنل را از اینجا مدیریت کنید.']];
NAV.push(['tun','تانل','tun','ساخت و مدیریت تانل BackPack بین سرور ایران و خارج؛ هر سمت می‌تواند همین سرور، یکی از نودها یا سرور دیگری با SSH باشد.']);
NAV.push(['arvan','CDN آروان','globe','دامنه‌ها و تنظیمات اتصال به سرور اصلی را مدیریت کنید.']);
NAV.push(['warp','WARP','globe','خروجی Cloudflare برای اینباندهای محلی Xray'],['move','مهاجرت','server','انتقال پنل به سرور تازه و تهیهٔ بستهٔ بازیابی']);
NAV.push(['tor','Tor','tor','لوکیشن‌های Tor روی همین سرور (بدون سرور دوم): کشور را انتخاب کنید، پینگ‌ها را ببینید و با یک کلیک اینباند آن کشور را بسازید.']);
NAV.push(['api','API و مستندات','api','اتصال پنل به ربات تلگرام یا سایت برای فروش خودکار: کلید API بسازید و طبق مستندات زیر کلاینت بسازید، تمدید کنید و لینک اشتراک را تحویل بدهید.']);
const NAV_A=[['cli','کاربران','users','کلاینت‌های خودتان را اینجا بسازید و مدیریت کنید.'],['api','API و مستندات','api','کلید API خودتان را بسازید، سقف حجم و زمانش را کم و زیاد کنید و ربات یا سایتتان را وصل کنید؛ مصرف فقط از کلاینت‌هایی که با همان کلید ساخته می‌شوند کم می‌شود.']];
NAV.push(['grp','گروه','group17','اینباندها را یک‌بار در گروه انتخاب و اشتراک اعضا را هم‌زمان مدیریت کنید.']);
NAV.sort((a,b)=>['home','cli','inb','grp','nod','tun','sta','adm','api','tor','arvan','warp','move','set'].indexOf(a[0])-['home','cli','inb','grp','nod','tun','sta','adm','api','tor','arvan','warp','move','set'].indexOf(b[0]));
const isA=()=>S&&S.role==='admin';
function fmtUp(sec){sec=Math.max(0,sec|0);const d=Math.floor(sec/86400),h=Math.floor(sec%86400/3600),m=Math.floor(sec%3600/60);return d?d+'d '+h+'h':h?h+'h '+m+'m':m+'m'}
function statusBar(){const u=(S.panel&&S.panel.upd)||{},vl=S.inbounds.filter(i=>i.proto==='vless'||i.proto==='ss'||i.proto==='trojan'),vu=vl.filter(i=>i.up).length;
 const up=S.panel&&S.panel.started?fmtUp(Date.now()/1000-S.panel.started):'';
 let h=`<button class="sp ok" onclick="statusModal()" title="وضعیت پنل"><i class="dot"></i><b>Sepi</b><span>در حال اجرا</span><em>v${esc(u.current||'')}</em></button>`;
 if(vl.length)h+=`<span class="sp ${vu==vl.length?'ok':vu?'wr':'bd'} sm2"><i class="dot"></i><b>VLESS</b><em>${vu}/${vl.length}</em></span>`;
 if(u.available)h+=`<button class="sp upd" onclick="statusModal()" title="نسخهٔ جدید در گیت‌هاب"><svg class="ic" viewBox="0 0 24 24"><path d="M12 19V5M5 12l7-7 7 7"/></svg><span>پنل نیاز به آپدیت دارد</span><em>v${esc(u.latest)}</em></button>`;
 return h}
function statusModal(){const u=S.panel.upd||{};
 const m=modal(`<h2>وضعیت پنل</h2><div class="kv"><span>نسخهٔ نصب‌شده</span><b dir="ltr">v${esc(u.current)}</b><span>${u.source==='release'?'آخرین انتشار یا تگ':'نسخهٔ شاخهٔ نصب'}</span><b dir="ltr">${u.latest?'v'+esc(u.latest):'—'}</b><span>زمان فعالیت</span><b dir="ltr">${fmtUp(Date.now()/1000-S.panel.started)}</b></div>
 ${u.err?`<p class="mut" role="alert">${esc(u.err)}</p>`:!u.latest?'<p class="mut">هنوز نسخه‌ای از گیت‌هاب دریافت نشده است.</p>':u.available?`<p class="updnote">نسخهٔ جدید منتشر شده. برای آپدیت در ترمینال سرور بزنید (دیتابیس و رمز حفظ می‌شود):</p><pre class="cmd" dir="ltr">sepipanel update</pre>${u.url?`<a class="s" style="display:inline-block;text-decoration:none;padding:8px 14px" href="${esc(u.url)}" target="_blank" rel="noopener">مشاهده در گیت‌هاب</a>`:''}`:u.source==='release'?'<p class="mut">فایل نسخهٔ شاخه در دسترس نبود. فقط انتشارها یا تگ‌های گیت‌هاب بررسی شدند.</p>':u.current===u.latest?'<p class="mut">پنل شما به‌روز است ✔</p>':'<p class="mut">نسخهٔ نصب‌شده از نسخهٔ اعلام‌شده در گیت‌هاب جدیدتر است.</p>'}
 <div class="mfoot"><button class="s" id="mc">بستن</button><button class="p" id="mk">بررسی دوباره</button></div>`);
 m.querySelector('#mc').onclick=()=>m.remove();
 const btn=m.querySelector('#mk');
 btn.onclick=async()=>{
  btn.disabled=true;btn.textContent='در حال بررسی…';
  try{
   const info=await api('/update/check','POST');
   if(!S||isA()||!m.isConnected)return;
   S.panel.upd=info;m.remove();
   if(TAB==='home')render();
   statusModal()
  }catch(e){toast(e.message,1)}
  finally{btn.disabled=false;btn.textContent='بررسی دوباره'}
 }}

const pageIcon={home:'layout-dashboard',sta:'activity',cli:'users',nod:'server',inb:'layers',grp:'group17',api:'key-round',adm:'shield-check',set:'settings',arvan:'globe',warp:'globe',move:'server',tor:'globe',tun:'waypoints'};
const userDays=c=>c.expiry?Math.ceil((c.expiry-S.server.now)/86400):null;
const near=c=>c.state==='active'&&userDays(c)>0&&userDays(c)<=3;
const crowded=c=>c.state==='active'&&c.limit_bytes>0&&(c.up_bytes+c.down_bytes)>=c.limit_bytes*.9;
function alerts(){
 const a=[];
 const add=(n,label,key,filter='')=>{if(n)a.push({label:fa(n)+' '+label,key,filter})};
 if(!isA()){
  add(S.nodes.filter(n=>n.checked&&!n.online).length,'نود قطع یا بدون پاسخ','nod');
  if(S.panel.backup.error)a.push({label:'بکاپ خودکار ناموفق بود',key:'set'});
  if(S.panel.upd.available)a.push({label:'نسخهٔ جدید پنل آماده است',key:'status'});
  if(subOK===false)a.push({label:'مسیر ساب پاسخ معتبر نداد',key:'sta'})
 }
 for(const [f,label] of [['soon','اشتراک تا سه روز دیگر منقضی می‌شود'],['low','اشتراک با ۱۰٪ یا کمتر حجم باقی‌مانده'],['limit','اشتراک با حجم تمام‌شده'],['expired','اشتراک منقضی']])
  add(S.clients.filter(c=>matchState(c,f)).length,label,'cli',f);
 return a
}
function navTo(key,f='all'){
 if(key==='status'){statusModal();return}
 TAB=key;filterState=f;groupFilter='all';CQ='';CP=1;CF='all';chosen.clear();selecting=false;
 render();window.scrollTo(0,0)
}
function sheet(items,title){
 const m=modal(`<h2>${title}</h2>${items.map((a,i)=>`<button class="choice raw" data-idx="${i}">${ico(pageIcon[a.key]||'activity')}${esc(a.label)}<span class="spacer"></span>${ico('chevron-left',16)}</button>`).join('')||'<p class="mut">اعلان جدیدی ندارید.</p>'}<div class="mfoot"><button class="s">بستن</button></div>`);
 m.querySelectorAll('[data-idx]').forEach(b=>b.onclick=()=>{const a=items[b.dataset.idx];m.remove();a.run?a.run():navTo(a.key,a.filter)});
 m.querySelector('.mfoot button').onclick=()=>m.remove()
}
function findAll(){
 const m=modal(`<h2>جستجو</h2><div class="fg"><input type="search" id="wideq" dir="auto" placeholder="${isA()?'نام یا شناسهٔ کاربر':'کاربر، نود یا اینباند'}"></div><div id="found"></div><div class="mfoot"><button class="s">بستن</button></div>`);
 const input=m.querySelector('input'),out=m.querySelector('#found');
 m.querySelector('button').onclick=()=>m.remove();
 input.oninput=()=>{
  const k=input.value.trim().toLowerCase();
  const hits=['cli','nod','inb'].flatMap((key,i)=>([S.clients,isA()?[]:S.nodes,isA()?[]:S.inbounds][i]).filter(r=>(r.name+' '+r.id).toLowerCase().includes(k)).slice(0,8).map(r=>({key,r})));
  out.innerHTML=hits.map(({key,r},i)=>`<button class="raw choice" data-idx="${i}">${ico(pageIcon[key])}${esc(r.name)} <small class="mut">#${r.id}</small></button>`).join('')||'نتیجه‌ای پیدا نشد';
  out.querySelectorAll('button').forEach(b=>b.onclick=()=>{const {key,r}=hits[b.dataset.idx];m.remove();navTo(key);
   if(key==='cli'){$('#cq').value=r.name;setQ(r.name)}
   else if(key==='nod')nodEdit(r.id);else editInb(r.id)})
 };input.oninput();input.focus()
}
document.addEventListener('keydown',e=>{
 if(e.key==='Escape'){const a=document.querySelectorAll('.ov');if(a.length)a[a.length-1].remove()}
 if(S&&(e.ctrlKey||e.metaKey)&&e.key.toLowerCase()==='k'&&!$('.ov')){e.preventDefault();findAll()}
});
function menuItems(){return (isA()?NAV_A:NAV).map(([key,label])=>({key,label})).concat([{key:'exit',label:'خروج از حساب',run:logout}])}
function render(){
 const NV=isA()?NAV_A:NAV;
 if(!NV.some(n=>n[0]===TAB))TAB='cli';
 if(groupFilter!=='all'&&groupFilter!=='0'&&!groupById(groupFilter))groupFilter='all';
 const cur=NV.find(n=>n[0]===TAB);
 const name=S.panel.user||'',notice=alerts(),phone=isA()?['cli','api']:['home','cli','nod'];
 const avatar=`<span class="avatar">${esc(name.slice(0,1).toUpperCase())}</span>`;
 const draw={home:dashHTML,cli:cliHTML,sta:staHTML,adm:admHTML,inb:inbHTML,grp:groupsHTML,nod:nodHTML,api:apiHTML,tun:tunHTML,arvan:arvanHTML,warp:warpHTML,move:moveHTML,tor:torHTML,set:setHTML};
 const buttons=NV.map(([k,label])=>`${k==='adm'?'<div class="group">ابزارها و تنظیمات</div>':''}<button class="navitem raw ${k===TAB?'sel':''}" onclick="navTo('${k}')">${ico(pageIcon[k],20)}${label}</button>`).join('');
 $('#app').innerHTML=`<div class="studio"><aside class="rail">${mark}<div class="group">مدیریت</div>${buttons}
 <div class="spacer"></div>${isA()?'':`<button class="version raw" onclick="statusModal()">${ico('circle-check',16)}${S.panel.upd.available?'آپدیت موجود است':'نسخهٔ پنل'}<b dir="ltr">v${esc(S.panel.upd.current)}</b></button>`}
 <div class="profile">${avatar}<div>${esc(name)}<small>${isA()?'مدیر فروش':'مدیر اصلی'}</small></div><button class="raw" aria-label="خروج" onclick="logout()">${ico('log-out')}</button></div></aside>
 <div class="stage"><header class="mast"><div class="m">${mark}</div>
 <button class="find desk raw" onclick="findAll()">${ico('search')}${isA()?'جستجوی کاربران':'جستجوی کاربر، نود یا اینباند…'}<kbd>Ctrl K</kbd></button><span class="spacer"></span>
 <button class="muted desk raw" onclick="load()">${ico('refresh-cw',15)}آخرین به‌روزرسانی ${new Date(S.server.now*1000).toLocaleTimeString('fa-IR',{hour:'2-digit',minute:'2-digit'})}</button>
 <button class="m raw" aria-label="جستجو" onclick="findAll()">${ico('search',21)}</button>
 <button class="bell raw ${notice.length?'lit':''}" aria-label="اعلان‌ها" onclick="sheet(alerts(),'اعلان‌ها')">${ico('bell',21)}</button>${themeButton()}</header>
 <div class="surface"><div class="rr heading"><h1>${esc(cur[1])}</h1>${TAB==='home'?subStatus():TAB==='cli'?`<span class="count">${fa(S.clients.length)}</span>`:''}<span class="spacer"></span>
 ${['home','cli'].includes(TAB)?`<button class="add raw" onclick="newCli()">${ico('plus',18)}افزودن کاربر</button>`:''}</div>
 ${draw[TAB]()}</div></div></div>
 <nav class="dock">${phone.map(k=>`<button class="raw ${TAB===k?'active':''}" onclick="navTo('${k}')">${ico(pageIcon[k],21)}${NV.find(n=>n[0]===k)[1]}</button>`).join('')}
 <button class="raw ${phone.includes(TAB)?'':'active'}" onclick="sheet(menuItems(),'منوی پنل')">${ico('menu',21)}بیشتر</button></nav>`;
 if(TAB==='sta')staStart();else staStop();
 if(TAB==='home')refreshBoard()
}


const colors=['#608fff','#35d4ad','#b39bff','#ffb760'];
function linePlot(points,width,height,color,id,ceiling,stroke=2){
 let svg=`<defs><linearGradient id="${id}" x2="0" y2="1"><stop stop-color="${color}" stop-opacity=".32"/><stop offset="1" stop-color="${color}" stop-opacity="0"/></linearGradient></defs>`;
 let i=0,dx=width/Math.max(1,points.length-1);
 while(i<points.length){
  if(points[i]==null){i++;continue}
  const first=i;let d='',x=0,y=0;
  while(i<points.length&&points[i]!=null){
   const py=height*(1-points[i]/ceiling);x=i*dx;
   d+=i===first?`M${x} ${py}`:` C${x-dx*.5} ${y} ${x-dx*.5} ${py} ${x} ${py}`;
   y=py;i++
  }
  svg+=`<path d="${d} L${x} ${height} H${first*dx} Z" fill="url(#${id})"/><path d="${d}" stroke="${color}" stroke-width="${stroke}" fill="none"/><circle cx="${x}" cy="${y}" r="2.5" fill="${color}"/>`
 }
 return svg
}
function metricCards(d){
 const count=S.clients.length,on=S.clients.filter(c=>c.online).length,soon=S.clients.filter(near).length;
 const latest=d?d.samples.slice(-18):[],vol=fmtB(d?.today||0).split(' ');
 return '<div class="metrics">'+[
 ['users','کل کاربران',fa(count),fa(S.clients.filter(c=>c.created>=S.server.now-604800).length)+' کاربر جدید در ۷ روز','users','all'],
 ['radio','آنلاین',fa(on),fa(count?100*on/count:0)+'٪ از کل کاربران','online','online'],
 ['arrow-down-up','ترافیک امروز',d?vol[0]+'<small> '+vol[1]+'</small>':'…','از نیمه‌شب سرور','bytes','stats'],
 ['clock-3','نزدیک انقضا',fa(soon),'تا سه روز آینده','soon','soon']
 ].map(([icon,name,value,caption,key,link],i)=>{
  const a=latest.map(s=>key==='bytes'?(s.rx+s.tx)/s.seconds:s[key]);
  const plot=a.length?linePlot(a,86,36,colors[i],'metric'+i,Math.max(...a,1)*1.12):'';
  return `<button class="raw pane metric" onclick="${link==='stats'?"navTo('sta')":`navTo('cli','${link}')`}" style="--c:${colors[i]}"><div class="rr"><i class="tile">${ico(icon,18)}</i>${name}</div><div class="rr nums"><strong dir="ltr">${value}</strong><svg class="spark" width="89" height="39" viewBox="-3 -3 92 42">${plot}</svg></div><div class="foot">${caption}</div></button>`
 }).join('')+'</div>'
}
function trafficPlot(d){
 if(!d.samples.length)return '<div class="empty">اولین نمونه پس از حدود یک دقیقه ثبت می‌شود.</div>';
 const mobile=innerWidth<620,w=mobile?303:625,h=mobile?141:179;
 const series=['rx','tx'].map(k=>{const a=Array(d.count).fill(null);for(const r of d.samples)a[r.bucket]=r[k]*8/1e6/r.seconds;return a});
 const top=Math.max(0.01,...series.flat().filter(n=>n!=null)),unit=10**Math.floor(Math.log10(top)),ceil=Math.ceil(top*1.07/unit)*unit;
 const scale=Array.from({length:5},(_,i)=>`<path d="M0 ${h*i/4}h${w}" stroke="var(--line)" stroke-dasharray="3 4"/><text x="-7" y="${h*i/4+4}" text-anchor="end">${+(ceil*(1-i/4)).toPrecision(3)}</text>`).join('');
 const n=mobile?3:6;
 const ticks=Array.from({length:n+1},(_,i)=>{
  const t=new Date(1000*(d.start+d.count*d.step*i/n));
  const label=period===1?t.toLocaleTimeString('fa-IR',{hour:'2-digit',minute:'2-digit'}):t.toLocaleDateString('fa-IR',{month:'numeric',day:'numeric'});
  return `<text x="${i*w/n}" y="${h+22}" text-anchor="${i===0?'start':i===n?'end':'middle'}">${label}</text>`
 }).join('');
 const hit=d.samples.map(s=>`<rect x="${(s.bucket-.5)*w/(d.count-1)}" y="0" width="${w/(d.count-1)}" height="${h}" fill="transparent"><title>${new Date((d.start+s.bucket*d.step)*1000).toLocaleString('fa-IR')} · دریافت ${fmtB(s.rx)} · ارسال ${fmtB(s.tx)}</title></rect>`).join('');
 return `<svg class="big" viewBox="-40 -8 ${w+49} ${h+38}" direction="ltr">${scale}${ticks}${series.map((a,i)=>linePlot(a,w,h,colors[i],'area'+i,ceil,2.3)).join('')}${hit}</svg>`
}
function flag(code){
 return /^[A-Z]{2}$/.test(code||'')?`<span class="country" title="${code}">${[...code].map(l=>String.fromCodePoint(127397+l.charCodeAt(0))).join('')}</span>`:ico('server',18)
}
const nodeState=n=>!n.checked?'در انتظار':n.online?'آنلاین':'بدون پاسخ';
function nodeRows(){
 const rows=S.nodes.map(n=>`<div class="nrow"><div class="name">${flag(n.country)}<bdi>${esc(n.name)}</bdi></div><span class="pill" style="--col:${n.online?'var(--ok)':'var(--warn)'}">${nodeState(n)}</span><span class="desk">${fa(n.online_count)} نفر</span><span dir="ltr" class="ping">${ico('chart-no-axes-column-increasing',15)}${n.latency==null?'—':n.latency+' ms'}</span><div class="percent desk"><div class="bar13"><i style="background:${n.cpu>=85?colors[3]:colors[0]};width:${n.cpu||0}%"></i></div>${n.cpu==null?'—':fa(n.cpu)+'٪'}</div><button class="raw" aria-label="ویرایش نود" onclick="nodEdit(${n.id})">${ico('ellipsis',18)}</button></div>`).join('');
 return `<div class="pane nodes"><div class="rr title">وضعیت نودها<span class="spacer"></span><button class="raw link" onclick="navTo('nod')">مدیریت نودها ${ico('arrow-left',16)}</button></div>
 ${rows?`<div class="nrow th"><span>نام نود</span><span>وضعیت</span><span class="desk">کاربران آنلاین</span><span>تأخیر SSH</span><span class="desk">بار پردازنده</span><span></span></div>${rows}`:'<div class="empty">هنوز نودی ثبت نشده است. <button class="s" onclick="nodNew()">افزودن نود</button></div>'}</div>`
}
function boardView(d){
 const y=d?.live,ms=n=>n==null?'—':(8*n/1e6).toFixed(2),bar=(label,n,icon,c)=>`<div class="rr use">${ico(icon,17)}${label}<b>${n==null?'—':fa(Math.round(n))+'٪'}</b></div><div class="bar13"><i style="width:${n||0}%;background:${colors[c]}"></i></div>`;
 return metricCards(d)+`<div class="pair"><div class="pane traffic"><div class="rr title">ترافیک شبکه<span class="spacer"></span><select class="select13" aria-label="بازه ترافیک" onchange="period=+this.value;board=null;refreshBoard()">
 ${[[1,'۲۴ ساعت اخیر'],[7,'۷ روز اخیر'],[30,'۳۰ روز اخیر']].map(([k,v])=>`<option value="${k}" ${k===period?'selected':''}>${v}</option>`).join('')}</select></div>
 <div class="legend"><span><i></i>دانلود <b dir="ltr">${ms(y?.rx)} <small>Mbps</small></b></span><span><i></i>آپلود <b dir="ltr">${ms(y?.tx)} <small>Mbps</small></b></span></div>
 ${d?trafficPlot(d):'<div class="empty">دریافت آمار…</div>'}
 <small class="mut">میانگین سرعت به Mbps · زمان‌های بدون داده خالی‌اند</small></div>
 <div class="pane server13"><div class="rr title">منابع سرور<span class="spacer"></span><button class="raw link" onclick="navTo('sta')">جزئیات ${ico('arrow-left',16)}</button></div>
 ${bar('پردازنده',y?.cpu,'cpu',0)}${bar('حافظهٔ رم',y?.ram,'memory-stick',2)}${bar('دیسک',d?.disk,'hard-drive',1)}
 <div class="uptime">${ico('timer',16)}زمان فعالیت پنل <b>${d?dur(d.uptime):'—'}</b></div></div></div>`+nodeRows()
}
function dashHTML(){return `<div id="board">${boardView(board)}</div>`}
async function refreshBoard(){
 const seq=++boardSeq;
 try{const data=await api('/dashboard?days='+period);if(seq===boardSeq&&$('#board')&&S&&!isA()){board=data;$('#board').innerHTML=boardView(data)}}
 catch(e){if($('#board'))toast('دریافت آمار ناموفق بود',1)}
}


async function logout(){await api('/logout','POST');showLogin()}
/* ---------- API و مستندات ---------- */
let APK=null,APD=null;
const apiDt=t=>t?new Date(t*1000).toLocaleString('fa-IR'):'هرگز';
const KST={active:['فعال','ok'],disabled:['غیرفعال','bad'],expired:['منقضی','bad'],limit:['اتمام حجم','bad']};
function apiHTML(){setTimeout(apiLoad,0);return `<div class="bar2"><span class="mut sm">کلید API به ربات تلگرام یا سایت شما اجازه می‌دهد کلاینت بسازد، تمدید کند و لینک اشتراک را تحویل بدهد.</span><button class="p" onclick="apiNew()">+ کلید جدید</button></div><div id="apiBox">${apiBody()}</div><div id="apiDoc" class="dk">${APD||'<div class="empty">در حال بارگذاری مستندات…</div>'}</div>`}
async function apiLoad(){if(TAB!=='api')return;try{APK=await api('/apikeys')}catch(e){toast(e.message,1);return}const b=$('#apiBox');if(b)b.innerHTML=apiBody();
 if(!APD){try{APD=(await api('/docs')).html}catch(e){toast(e.message,1);return}const d=$('#apiDoc');if(d)d.innerHTML=APD}}
function apiBody(){if(!APK)return '';return APK.keys.map(k=>{const st=KST[k.state]||[k.state,''],pct=k.limit_bytes?Math.min(100,k.used_bytes*100/k.limit_bytes):0;
 return `<article class="card ${k.state=='active'?'up':''}"><div class="row"><h3>${esc(k.name)}<small dir="ltr">${esc(k.prefix)}…</small></h3><span class="b ${st[1]}">${st[0]}</span></div>${k.limit_bytes?`<div class="pg"><i style="width:${pct}%"></i></div>`:''}
 <div class="meta">${isA()?'':`<span>حساب: <b>${esc(k.account)}</b></span>`}<span>کلاینت‌های ساخته‌شده: <b>${k.clients}</b></span><span>مصرف: <b>${fmtB(k.used_bytes)}</b> / <b>${k.limit_bytes?fmtB(k.limit_bytes):'نامحدود'}</b></span><span>باقی‌مانده: <b>${k.limit_bytes?fmtB(Math.max(0,k.limit_bytes-k.used_bytes)):'نامحدود'}</b></span><span>انقضا: <b style="direction:rtl">${k.expiry?apiDt(k.expiry):'بدون انقضا'}</b></span><span>آخرین استفاده: <b>${apiDt(k.last_used)}</b></span></div>
 <div class="acts"><button class="s" onclick="apiEdit(${k.id})">ویرایش سهمیه</button><button class="s" onclick="apiTog(${k.id})">${k.enabled?'غیرفعال‌سازی':'فعال‌سازی'}</button><button class="s d" onclick="apiDel(${k.id})">حذف</button></div></article>`}).join('')||'<div class="empty">هنوز کلیدی نساخته‌اید.</div>'}
function apiNew(){const ads=isA()?[]:(S.admins||[]).filter(a=>a.enabled);
 const m=modal(`<h2>کلید API جدید</h2><div id="apF"><div class="g2"><div class="fg"><label>نام کلید (مثلاً ربات تلگرام)</label><input id="ap_nm"></div>
 ${isA()?'':`<div class="fg"><label>این کلید با کدام حساب کار کند؟</label><select id="ap_ad"><option value="0">مدیر اصلی — دسترسی کامل به همه‌ی کلاینت‌ها</option>${ads.map(a=>`<option value="${a.id}">ادمین: ${esc(a.username)} — فقط کلاینت‌های خودش</option>`).join('')}</select></div>`}
 <div class="fg"><label>سقف حجم این کلید (گیگ، 0 = نامحدود)</label><input id="ap_gb" dir="ltr" value="0"></div><div class="fg"><label>اعتبار کلید (روز، 0 = بدون انقضا)</label><input id="ap_dy" dir="ltr" value="0"></div></div>
 <small class="mut">مصرف این سقف فقط از کلاینت‌هایی کم می‌شود که با همین کلید ساخته شوند. بعداً هر وقت خواستید سقف را کم و زیاد کنید.${isA()?'':' برای ربات فروش بهتر است یک ادمین جدا با سقف حجم و زمان بسازید و کلید را به او وصل کنید.'}</small></div>
 <div class="mfoot"><button class="s" id="ap_c">بستن</button><button class="p" id="ap_s">ساخت کلید</button></div>`);
 m.querySelector('#ap_c').onclick=()=>{m.remove();apiLoad()};
 m.querySelector('#ap_s').onclick=async()=>{const g=i=>m.querySelector('#'+i);try{const r=await api('/apikeys','POST',{name:g('ap_nm').value.trim(),admin_id:g('ap_ad')?g('ap_ad').value:0,limit_gb:g('ap_gb').value,days:g('ap_dy').value});
  g('apF').innerHTML=`<div class="b ok">کلید ساخته شد. همین حالا کپی کنید؛ دوباره نمایش داده نمی‌شود.</div><pre dir="ltr" style="user-select:all;word-break:break-all;white-space:pre-wrap;margin:10px 0;padding:10px;background:#050a16;border-radius:8px">${esc(r.key)}</pre><button class="s" onclick="copy('${esc(r.key)}')">کپی کلید</button>`;g('ap_s').remove()}catch(e){toast(e.message,1)}}}
function apiEdit(id){const k=APK.keys.find(x=>x.id==id);if(!k)return;
 const m=modal(`<h2>سهمیه‌ی کلید «${esc(k.name)}»</h2><div class="g2"><div class="fg"><label>نام کلید</label><input id="ae_nm" value="${esc(k.name)}"></div>
 <div class="fg"><label>سقف حجم (گیگ، 0 = نامحدود)</label><input id="ae_gb" dir="ltr" value="${k.limit_bytes?+(k.limit_bytes/1073741824).toFixed(2):0}"><small>مصرف فعلی: ${fmtB(k.used_bytes)}</small></div>
 <div class="fg"><label>اضافه / کم کردن حجم (گیگ، منفی = کم)</label><input id="ae_ag" dir="ltr" placeholder="مثلاً 50 یا -10"></div>
 <div class="fg"><label>اضافه / کم کردن روز (منفی = کم)</label><input id="ae_ad" dir="ltr" placeholder="مثلاً 30 یا -5"><small>انقضای فعلی: ${k.expiry?apiDt(k.expiry):'بدون انقضا'}</small></div></div>
 <label class="chk"><span>مصرف کلید صفر شود</span><input type="checkbox" id="ae_ru"></label>
 <small class="mut" style="display:block;margin-top:8px">اگر هم «سقف حجم» و هم «اضافه/کم» را پر کنید، اول سقف جدید گذاشته و بعد تغییر اعمال می‌شود. با تمام شدن سقف، کلاینت‌های ساخته‌شده با این کلید قطع می‌شوند و با افزایش سقف خودکار وصل می‌شوند.</small>
 <div class="mfoot"><button class="s" id="ae_c">بستن</button><button class="p" id="ae_s">ذخیره</button></div>`);
 m.querySelector('#ae_c').onclick=()=>m.remove();
 m.querySelector('#ae_s').onclick=async()=>{const g=i=>m.querySelector('#'+i).value.trim();const b={name:g('ae_nm'),limit_gb:g('ae_gb'),reset_usage:m.querySelector('#ae_ru').checked};
  if(g('ae_ag'))b.add_gb=g('ae_ag');if(g('ae_ad'))b.add_days=g('ae_ad');
  try{const r=await api('/apikeys/'+id,'PUT',b);toast(r.warn||'ذخیره شد',!!r.warn);m.remove();apiLoad()}catch(e){toast(e.message,1)}}}
async function apiTog(id){try{await api('/apikeys/'+id+'/toggle','POST');apiLoad()}catch(e){toast(e.message,1)}}
async function apiDel(id){if(!confirm('این کلید حذف شود؟ هر ربات یا سایتی که از آن استفاده می‌کند از کار می‌افتد؛ کلاینت‌های ساخته‌شده می‌مانند.'))return;try{await api('/apikeys/'+id,'DELETE');apiLoad()}catch(e){toast(e.message,1)}}
/* ---------- Tor (لوکیشن‌های Tor روی همین سرور) ---------- */
let TOR=null,TORT=null,TORQ='',TORAUTO=false;const TORBUSY={},TORMSG={},TORTEST={};
const torC=()=>(S&&S.tor&&S.tor.countries)||[];
const torDt=t=>t?new Date(t*1000).toLocaleString('fa-IR'):'—';
let moveState='',warpState='',moving=false,warping=false;
function arvanRows(){
 return S.inbounds.filter(i=>['vless','trojan'].includes(i.proto)&&i.xcfg?.arvan_hosts).flatMap(i=>i.xcfg.arvan_hosts.split(',').map(host=>({i,host})))
}
function arvanHTML(){
 const rows=arvanRows();
 return `<div class="card"><div class="row"><div class="ch">${ico('globe')} ساخت اینباند آروان</div><span class="tag">TLS · 443</span></div>
 <p class="mut">دامنه‌های خودت را وارد کن. هر دامنه یک آدرس در ساب دارد و مصرف همه روی همان کلاینت حساب می‌شود. اولین دامنه برای لینک تکی است.</p>
 <div class="fg"><label for="avhosts">دامنه‌ها · حداکثر ۸ مورد، هر خط یکی</label><textarea id="avhosts" dir="ltr" rows="2" placeholder="edge.example.com"></textarea></div>
 <div class="g2"><div class="fg"><label for="avproto">پروتکل</label><select id="avproto"><option value="vless">VLESS</option><option value="trojan">Trojan</option></select></div>
 <div class="fg"><label for="avmode">روش انتقال</label><select id="avmode" onchange="avHint()"><option value="ws">WebSocket</option><option value="xhttp">XHTTP</option><option value="httpupgrade">HTTPUpgrade</option><option value="grpc">gRPC</option></select></div></div>
 <p id="avhint" class="mut sm">عبور WebSocket و پاسخ Upgrade را از مبدأ تا لبه بررسی کن.</p>
 <div class="acts"><button class="p" onclick="avNew()">ادامه در فرم اینباند</button></div>
 <details><summary>تنظیمات لازم در آروان و سرور اصلی</summary>
 <p>۱. رکورد ابری را به IP سرور اصلی وصل کن. گواهی لبه باید همهٔ نام‌ها را پوشش دهد.</p>
 <p>۲. سمت مبدأ HTTPS با اعتبارسنجی گواهی را فعال کن. گواهی معتبر همان دامنه‌ها را روی سرور نصب کن. برای پورت غیر ۴۴۳ نگاشت پورت یا پراکسی معکوس لازم است.</p>
 <p>۳. کش مسیر را خاموش کن و تنظیمات مدت اتصال، ارسال بدنه و پشتیبانی روش انتقال را در پلن خودت بررسی کن. برای اشتراک، کش مسیر /sub/ هم باید خاموش باشد.</p>
 <p>۴. پس از ساخت، اینباند را در گروه قرار بده. دامنه‌ها از زبانه TLS فرم اینباند قابل تغییرند.</p>
 <a href="https://docs.arvancloud.ir/fa/cdn/https-settings/" target="_blank" rel="noreferrer">مستندات HTTPS آروان</a></details></div>
 <div class="card" style="margin-top:14px"><div class="row"><div class="ch">اتصال‌ها · ${rows.length}</div>${rows.length?'<button class="s" onclick="avAll(this)">تست همه</button>':''}</div>
 <p class="mut sm">تست از سرور پنل روی نخستین IPv4 انجام می‌شود. پاسخ لبه یا حتی ارتقای WebSocket، اتصال نهایی کاربر و اینترنت خارجی را تضمین نمی‌کند.</p>
 ${rows.map(({i,host},n)=>`<div style="border-top:1px solid #8494aa33;padding:12px 0;overflow-wrap:anywhere"><bdi dir="ltr">${esc(host)}</bdi>
 <p class="mut sm">${esc(i.name)} · ${esc(i.proto)} · ${esc(i.xcfg.transport)} · ${i.enabled?'فعال':'خاموش'} · مبدأ ${i.port}</p>
 <div class="acts"><button class="s avtest" onclick="avProbe(${n},this)">تست مسیر</button><button class="s" onclick="checkInbound15(${+i.id},this)">بررسی مبدأ</button><button class="s" onclick="editInb(${+i.id})">ویرایش</button></div>
 <p id="avres${n}" role="status"></p></div>`).join('')||'<p class="mut">هنوز دامنه‌ای برای اینباندها ثبت نشده.</p>'}</div>
 <div class="card" style="margin-top:14px"><div class="ch">DNS آروان · اختیاری</div>
 <p class="mut sm">کلید محدود به دامنه را از طریق HTTPS وارد کن. کلید فقط برای همین درخواست استفاده و از فرم پاک می‌شود. پروفایل اینباند بدون کلید هم کار می‌کند.</p>
 <div class="fg"><label for="avkey">کلید API</label><input id="avkey" type="password" dir="ltr" autocomplete="off"></div>
 <div class="fg"><label for="avzone">دامنهٔ اصلی</label><input dir="ltr" id="avzone" placeholder="example.com"></div>
 <div class="acts"><button class="s" onclick="avDNS('zones',this)">دامنه‌های حساب</button><button class="s" onclick="avDNS('records',this)">خواندن رکوردها</button></div>
 <details><summary>افزودن رکورد ابری A</summary>
 <div class="g2"><div class="fg"><label for="avhost">زیردامنه کامل</label><input dir="ltr" id="avhost" placeholder="edge.example.com"></div>
 <div class="fg"><label for="avip">IPv4 عمومی مبدأ</label><input dir="ltr" id="avip"></div></div>
 <button class="p" onclick="avDNS('create',this)">ساخت رکورد جدید</button></details>
 <p id="avmsg" role="status"></p><div id="avlist" style="max-height:340px;overflow:auto;overflow-wrap:anywhere"></div></div>`
}
function avHint(){
 $('#avhint').textContent=({ws:'عبور WebSocket و پاسخ Upgrade را بررسی کن.',grpc:'نیاز به HTTP/2 در دو سمت، عبور gRPC و نام سرویس یکسان دارد.',xhttp:'روش ارسال را در فرم انتخاب کن. بافر پاسخ، کش و محدودیت بدنه در CDN روی نتیجه اثر می‌گذارند.',httpupgrade:'عبور هدرهای Upgrade و Connection لازم است.'})[$('#avmode').value]+' پشتیبانی پلن را جداگانه بررسی کن.'
}
function avNew(){
 const hosts=$('#avhosts').value.trim(),t=$('#avmode').value;
 if(!hosts)return toast('حداقل یک دامنه وارد کن',1);
 let name='arvan',j=1;while(S.inbounds.some(i=>i.name===name))name='arvan'+(++j);
 newInb({name,proto:$('#avproto').value,port:443,endpoint_port:443,x_security:'tls',x_transport:t,x_arvan_hosts:hosts,x_flow:'',x_host:'',x_authority:'',x_sni:'',x_tls_mode:'files',x_path:'/connect',x_service_name:'connect',x_alpn:t==='grpc'?'h2':t==='xhttp'?'h2,http/1.1':'http/1.1'})
}
async function avProbe(n,button){
 const {i,host}=arvanRows()[n],el=$('#avres'+n);
 button.disabled=true;el.textContent='بررسی DNS و TLS…';
 try{
 const r=await api('/arvan/check/'+i.id,'POST',{host});
 const stage=({upgraded:'ارتقای WebSocket تأیید شد',edge:'TLS لبه تأیید شد؛ عبور ترافیک بررسی نشده',certificate:'گواهی نامعتبر',ALPN:'مذاکره h2 ناموفق'})[r.stage]||'توقف در '+r.stage;
 el.textContent=[stage,r.ip,r.status&&'HTTP '+r.status,r.alpn,r.ms+' ms',r.expires&&'انقضا '+r.expires].filter(Boolean).join(' · ')
 }catch(e){el.textContent=e.message}finally{button.disabled=false}
}
async function avAll(btn){
 btn.disabled=true;
 try{for(const [n,b] of [...document.querySelectorAll('.avtest')].entries()){if(!btn.isConnected)break;if(!b.disabled)await avProbe(n,b)}}finally{btn.disabled=false}
}
async function avDNS(action,btn){
 if(!window.isSecureContext)return toast('HTTPS یا تونل localhost لازم است',1);
 const v=k=>$('#av'+k).value.trim(),host=v('host').toLowerCase(),zone=v('zone'),ip=v('ip'),key=v('key'),msg=$('#avmsg'),list=$('#avlist');
 if(!key)return toast('کلید API را وارد کن',1);
 if(action==='create'&&!confirm(`رکورد ابری جدید ${host} به مقصد ${ip} در ${zone} ساخته شود؟`))return;
 $('#avkey').value='';msg.textContent='در حال ارتباط با آروان…';list.replaceChildren();btn.disabled=true;
 try{
 const d=await api('/arvan/dns','POST',{action,key,zone,host,ip,confirm:host});
 if(action==='create'){msg.textContent=d.verified?'رکورد ابری ثبت و دوباره خوانده شد':'درخواست پذیرفته شد؛ پیش از تکرار، وضعیت را در آروان بررسی کن';return}
 const items=d.zones||d.records.filter(r=>['A','AAAA','CNAME'].includes(r.type));
 msg.textContent=items.length+' مورد';
 for(const item of items){
 const b=document.createElement('button');b.className='s';b.style.cssText='display:block;margin:6px 0;max-width:100%;white-space:normal;overflow-wrap:anywhere';b.dir='ltr';
 b.textContent=d.zones?item:[item.name,item.type,item.cloud?'CDN':'DNS',item.addresses.join(', '),'TTL '+item.ttl].join(' · ');
 b.onclick=()=>{if(d.zones)$('#avzone').value=item;else $('#avhosts').value=[...new Set([v('hosts'),item.name].filter(Boolean))].join('\n');toast('به فرم اضافه شد')};
 list.appendChild(b)
 }
 }catch(e){msg.textContent=e.message}finally{btn.disabled=false}
}

function warpHTML(){
 return `<div class="card"><div class="ch">Cloudflare WARP</div>
 <p>خروجی پراکسی محلی روی <bdi>127.0.0.1:40000</bdi> برای VLESS، Trojan و Shadowsocks. فقط TCP و DNS؛ بقیهٔ UDP مسدود است. قطع پراکسی باعث قطع مسیر می‌شود.</p>
 <p class="mut">روی سرور تازه، بستهٔ رسمی و سرویس WARP نصب و در حالت Proxy تنظیم می‌شوند. اگر قبلاً ثبت‌نام کرده‌اید، حالت Proxy را روی خود سرور تنظیم کنید.</p>
 <p id="wstatus" role="status">${esc(warpState||'وضعیت هنوز تست نشده')}</p>
 <div class="acts"><button class="s" onclick="warpAction(true)">نصب و اتصال</button><button class="s" onclick="warpAction(false)">تست خروجی</button>
 <button class="p" onclick="newInb({proto:'vless',x_exit:'warp',node_id:'0',x_security:'reality'})">+ اینباند WARP</button></div></div>`
}
async function warpAction(setup){
 if(warping)return;
 if(setup&&!confirm('شرایط استفاده Cloudflare WARP را می‌پذیرید و اجازه نصب بسته و ثبت‌نام روی این سرور را می‌دهید؟'))return;
 warping=true;
 function show(t){warpState=t;if($('#wstatus'))$('#wstatus').textContent=t}
 try{show('در حال بررسی…');
 if(setup){const r=await api('/warp/setup','POST',{consent:true});await torJob(r.job,show);await new Promise(r=>setTimeout(r,3000))}
 const d=await api('/warp');show(d.connected?'اتصال WARP تأیید شد · '+d.country:d.installed?'خروجی تأیید نشد؛ وضعیت warp-cli و حالت Proxy را بررسی کنید':'پراکسی WARP شناسایی نشد')
 }catch(e){show(e.message)}finally{warping=false}
}
function moveHTML(){
 return `<div class="card"><div class="ch">انتقال به سرور تازه</div>
 <p>سرور مقصد باید Debian یا Ubuntu با دسترسی root باشد. پنل مبدأ فعال می‌ماند. تغییرات بعد از تهیهٔ بسته منتقل نمی‌شوند.</p>
 <div class="g2">${[['host','IPv4 مقصد'],['port','پورت SSH'],['old','IPv4 قبلی برای جایگزینی (اختیاری)'],['fingerprint','اثر انگشت کلید SSH مقصد (SHA256)']].map(([k,l])=>`<div class="fg"><label for="m${k}">${l}</label><input id="m${k}" dir="ltr" value="${k==='port'?'22':''}"></div>`).join('')}</div>
 <p class="mut sm">در کنسول معتبر مقصد اجرا کنید و بخش SHA256 را کپی کنید.</p>
 <code dir="ltr" style="overflow-wrap:anywhere">ssh-keygen -lf /etc/ssh/ssh_host_ed25519_key.pub</code>
 <div class="fg"><label for="mcredential">رمز root یا کلید خصوصی بدون گذرواژه</label><textarea dir="ltr" autocomplete="off" spellcheck="false" style="-webkit-text-security:disc" id="mcredential"></textarea></div>
 <div class="fg"><label for="mpassword">رمز مدیر اصلی پنل برای انتقال یا دانلود</label><input id="mpassword" type="password" autocomplete="off"></div>
 <p class="mut">فقط از HTTPS یا تونل محلی استفاده کنید. بسته شامل کلیدها و رمزهاست؛ پیش از خرابی، آن را در فضای رمزگذاری‌شده خارج از سرور نگه دارید.</p>
 <div class="acts"><button class="p" onclick="moveRun(false)">نصب و انتقال</button><button class="s" onclick="moveRun(true)">دانلود بستهٔ بازیابی</button></div>
 <p role="status" id="mstatus">${esc(moveState)}</p>
 <p class="mut sm">پس از انتقال، فایروال، دسترسی پنل، DNS، تمدید TLS، تونل‌ها و ثبت‌نام WARP را جداگانه بررسی کنید. بازیابی آفلاین طبق راهنمای GitHub انجام می‌شود.</p></div>`
}
async function moveRun(download){
 if(moving)return;
 if(!window.isSecureContext)return toast('ابتدا از HTTPS یا localhost وارد شوید',1);
 if(!download&&!confirm('همه اطلاعات و کلیدهای پنل به این سرور مورد اعتماد منتقل و سرویس‌ها فعال شوند؟'))return;
 const value=k=>$('#m'+k).value;
 const data={download,password:value('password')};
 if(!download)for(const k of ['host','port','old','fingerprint','credential'])data[k]=value(k);
 $('#mpassword').value=$('#mcredential').value='';moving=true;
 function show(t){moveState=t;if($('#mstatus'))$('#mstatus').textContent=t}
 try{show('در حال آماده‌سازی…');
 if(download){
 const r=await fetch(BASE+'/api/migrate',{method:'POST',headers:{'Content-Type':'application/json','X-Requested-With':'sepipanel'},body:JSON.stringify(data)});
 if(!r.ok||!r.headers.get('content-type')?.includes('gzip'))throw Error((await r.json()).error||'خطای دانلود');
 const a=document.createElement('a');a.href=URL.createObjectURL(await r.blob());a.download='sepipanel.tar.gz';a.click();setTimeout(()=>URL.revokeObjectURL(a.href),60000);show('بسته آماده شد؛ ذخیره شدن فایل را بررسی کنید')
 }else{const r=await api('/migrate','POST',data);await torJob(r.job,show)}
 }catch(e){show(e.message)}finally{moving=false}
}

function torHTML(){setTimeout(torLoad,0);
 return `<div class="bar2"><span class="mut sm">هر کشور یک «لوکیشن» است که روی همین سرور با Tor ساخته می‌شود (بدون سرور دوم). یک کشور را انتخاب کنید و «ساخت لوکیشن» را بزنید؛ بقیه‌اش خودکار است. توجه: فقط TCP کار می‌کند (UDP/QUIC بلاک می‌شود)، سرعت کمتر و پینگ بیشتر از اتصال مستقیم است.</span>
 <div class="acts"><button class="s" onclick="torBridgeModal()">Bridge</button><button class="p" onclick="torScan()">اسکن کشورها و پینگ</button></div></div>
 <div class="bar2"><input id="tq" class="fsel srch" type="search" dir="auto" placeholder="جستجوی کشور…" value="${esc(TORQ)}" oninput="TORQ=this.value;torPaint()" autocomplete="off"><span class="mut sm" id="torInfo"></span></div>
 <div id="torBox">${torBody()}</div>`}
async function torLoad(){clearTimeout(TORT);if(TAB!=='tor')return;
 try{TOR=await api('/tor')}catch(e){if(e.message!=='نیاز به ورود')toast(e.message,1);TORT=setTimeout(torLoad,8000);return}
 if(!TORAUTO&&TOR.scan.state==='idle'&&!(TOR.scan.data||[]).length){TORAUTO=true;try{await api('/tor/scan','POST');TOR.scan.state='run'}catch(e){}}
 torPaint();
 const boot=TOR.locs.some(l=>l.running&&l.boot<100);
 TORT=setTimeout(torLoad,TOR.scan.state==='run'?2000:boot?4000:15000)}
function torPaint(){const b=$('#torBox');if(b)b.innerHTML=torBody();const i=$('#torInfo');if(i&&TOR){
 const s=TOR.scan;i.textContent=s.state==='run'?'در حال اسکن خروجی‌های Tor و اندازه‌گیری پینگ…':s.err?s.err:s.ts?'آخرین اسکن: '+torDt(s.ts):'';
 i.style.color=s.err&&s.state!=='run'?'#f87171':''}}
function torRows(){
 const loc={};(TOR.locs||[]).forEach(l=>loc[l.cc]=l);
 let base=(TOR.scan.data||[]).map(d=>({...d}));
 if(!base.length)base=torC().map(([cc,name,flag])=>({cc,name,flag,exits:null,share:null,ping:null}));
 const have=new Set(base.map(d=>d.cc));
 (TOR.locs||[]).forEach(l=>{if(!have.has(l.cc))base.push({cc:l.cc,name:l.name,flag:l.flag,exits:null,share:null,ping:null})});
 base.forEach(d=>d.loc=loc[d.cc]);
 const k=TORQ.trim().toLowerCase();
 base=base.filter(d=>!k||(d.name+' '+d.cc).toLowerCase().includes(k));
 const live=d=>d.loc&&d.loc.running?0:d.loc?1:2;
 base.sort((a,b)=>live(a)-live(b)||(a.ping==null)-(b.ping==null)||(a.ping||0)-(b.ping||0));
 return base}
function torRow(c){
 const L=c.loc,t=TORTEST[c.cc],busy=TORBUSY[c.cc],pg=c.ping,pct=pg==null?0:Math.max(8,Math.min(100,100-pg*0.4));
 const real=t&&t.ms?`<small>پینگ واقعی از مسیر Tor: <b>${t.ms}ms</b>${t.ip?` · آی‌پی خروجی: <b dir="ltr">${esc(t.ip)}</b>`:''}</small>`:'';
 const st=busy?['در حال کار…','warn']:!L?['فعال نیست','']:!L.running?['خاموش','bad']:L.boot>=100?['آماده','ok']:['اتصال '+L.boot+'٪','warn'];
 const tg=(c.exits!=null&&c.exits<3?'<span class="tag" title="خروجی کم؛ ممکن است ناپایدار باشد">خروجی کم</span>':'')+((L&&L.users)||[]).map(u=>`<span class="tag">${esc(u)}</span>`).join('');
 return `<div class="cr2 ${L&&L.running?'on':''}"><div class="c1"><b><span class="nm">${c.flag} ${esc(c.name)}</span></b><small dir="ltr">${esc(c.cc.toUpperCase())}${c.exits!=null?` · ${c.exits} خروجی · سهم ${c.share}٪`:''}</small><div class="tg">${tg}</div></div>
 <div class="c2"><div class="pg"><i style="width:${pct}%"></i></div><small>${pg==null?'پینگ تقریبی: نامشخص':'پینگ تقریبی تا خروجی‌ها: '+pg+'ms'}</small>${real}</div>
 <div class="c3"><span class="b ${st[1]}">${st[0]}</span><small>${busy?esc(TORMSG[c.cc]||''):L?'پورت محلی '+L.port:''}</small></div>
 <div class="c4 acts"><button class="s" ${busy?'disabled':''} onclick="torTest('${c.cc}')">تست پینگ واقعی</button><button class="p" onclick="torNewInb('${c.cc}')">ساخت لوکیشن</button>
 ${L?`<button class="s" ${busy?'disabled':''} onclick="torRestart('${c.cc}')">ری‌استارت</button>${L.users.length?'':`<button class="s d" ${busy?'disabled':''} onclick="torDel('${c.cc}')">حذف</button>`}`:''}</div></div>`}
function torBody(){
 if(!TOR)return '<div class="empty">در حال بارگذاری…</div>';
 const rows=torRows();
 const head=!TOR.installed?'<div class="b warn" style="margin-bottom:10px;display:block">Tor روی این سرور نصب نیست؛ هنگام ساخت اولین لوکیشن خودکار نصب می‌شود (حدود یک دقیقه). هر کشور فعال حدود '+TOR.mem_mb+' مگابایت رم مصرف می‌کند.</div>':'';
 if(!rows.length)return head+'<div class="empty">کشوری پیدا نشد.</div>';
 return head+`<div class="cl">${rows.map(torRow).join('')}</div>`}
async function torJob(id,on){for(;;){await new Promise(r=>setTimeout(r,1500));const j=await api('/tor/job/'+id);if(on)on(j.msg);if(j.state==='done')return j;if(j.state==='error')throw new Error(j.error||'خطا')}}
async function torTest(cc){TORBUSY[cc]=1;TORMSG[cc]='شروع تست…';torPaint();
 try{const r=await api('/tor/'+cc+'/test','POST');const j=await torJob(r.job,m=>{TORMSG[cc]=m;torPaint()});TORTEST[cc]=j.res;toast(`پینگ واقعی از مسیر Tor: ${j.res.ms}ms`)}
 catch(e){toast(e.message,1)}finally{delete TORBUSY[cc];torLoad()}}
async function torRestart(cc){TORBUSY[cc]=1;TORMSG[cc]='ری‌استارت…';torPaint();
 try{const r=await api('/tor/'+cc+'/restart','POST');await torJob(r.job,m=>{TORMSG[cc]=m;torPaint()});toast('ری‌استارت شد')}catch(e){toast(e.message,1)}finally{delete TORBUSY[cc];torLoad()}}
async function torDel(cc){if(!confirm('این لوکیشن Tor حذف شود؟ (سرویس Tor این کشور متوقف و پاک می‌شود)'))return;
 try{await api('/tor/'+cc,'DELETE');toast('حذف شد')}catch(e){toast(e.message,1)}torLoad()}
async function torScan(){try{await api('/tor/scan','POST');toast('اسکن شروع شد؛ چند ثانیه صبر کنید')}catch(e){toast(e.message,1)}torLoad()}
function torNewInb(cc){
 const c=torC().find(x=>x[0]==cc)||[cc,cc.toUpperCase(),''];
 const used=new Set(S.inbounds.map(i=>+i.port)),names=new Set(S.inbounds.map(i=>i.name));
 let port=443;for(const t of [443,8443,2053,2083,2087,2096,8880,2052,2082]){if(!used.has(t)){port=t;break}}
 if(used.has(port)){port=10000+Math.floor(Math.random()*50000)}
 let nm='tor-'+cc,n=2;while(names.has(nm))nm='tor-'+cc+(n++);
 newInb({proto:'vless',name:nm,remark:`${c[2]} ${c[1]} (Tor)`.trim(),port,x_exit:'tor:'+cc,x_security:'reality',x_flow:'xtls-rprx-vision'});
 const e=$('#f_port');if(e)e.value=port}
function torBridgeModal(){
 const m=modal(`<h2>Bridge (فقط اگر Tor روی سرور شما فیلتر است)</h2><div class="fg"><label>هر خط یک bridge (obfs4 یا ساده)</label><textarea id="tb_t" dir="ltr" spellcheck="false" style="min-height:150px" placeholder="obfs4 1.2.3.4:443 FINGERPRINT cert=... iat-mode=0">${esc(TOR?TOR.bridges:'')}</textarea>
 <small>اگر سرور شما خارج از ایران است و Tor مستقیم وصل می‌شود، این بخش را خالی بگذارید. Bridge را از bridges.torproject.org بگیرید. با ذخیره، روی همهٔ لوکیشن‌های فعال اعمال و Tor آن‌ها ری‌استارت می‌شود.</small></div>
 <div class="mfoot"><button class="s" id="tb_c">بستن</button><button class="p" id="tb_s">ذخیره و اعمال</button></div>`);
 m.querySelector('#tb_c').onclick=()=>m.remove();
 m.querySelector('#tb_s').onclick=async()=>{try{const r=await api('/tor/bridges','PUT',{bridges:m.querySelector('#tb_t').value});toast('در حال اعمال…');m.remove();await torJob(r.job);toast('Bridgeها اعمال شد');torLoad()}catch(e){toast(e.message,1)}}}
/* ---------- تانل (BackPack) ---------- */
let TUN=null,TUNT=null;
const TPH={online:['آنلاین','ok'],ready:['برقرار شد','warn'],down:['قطع','bad']};
function tunHTML(){setTimeout(tunLoad,0);return `<div class="bar2"><span class="mut sm">تانل بین سرور ایران و خارج با BackPack؛ هر سمت می‌تواند همین سرور یا یکی از نودها باشد. «برقرار شد» یعنی اتصال دو سرور باز است؛ «آنلاین» یعنی ترافیک هم از آن رد شده.</span><button class="p" onclick="tunNew()">+ تانل جدید</button></div><div id="tunBox">${tunBody()}</div>`}
async function tunLoad(){clearTimeout(TUNT);if(TAB!=='tun')return;try{TUN=await api('/tunnels')}catch(e){if(e.message!=='نیاز به ورود')toast(e.message,1);TUNT=setTimeout(tunLoad,8000);return}const b=$('#tunBox');if(b)b.innerHTML=tunBody();TUNT=setTimeout(tunLoad,5000)}
function tunBody(){
 if(!TUN)return '<div class="empty">در حال بارگذاری…</div>';
 if(!TUN.installed&&!TUN.tunnels.length)return '<div class="empty">بک‌پک روی این سرور نصب نیست؛ با «تانل جدید» خودکار نصب می‌شود.</div>';
 return TUN.tunnels.map(t=>{const p=TPH[t.phase]||TPH.down,tr=t.traffic||{},srv=t.role==='server',n=esc(t.name),h=t.host||0;
  return `<article class="card ${t.phase=='online'?'up':''}"><div class="row"><h3>${n}<small>${srv?'سرور ایران':'کلاینت خارج'}</small> <span class="tag">${esc(t.transport)}</span>${h?` <span class="tag">روی نود: ${esc(t.host_name)}</span>`:''}</h3><span class="b ${p[1]}">${p[0]}</span></div>
  <div class="meta"><span>وضعیت: <b>${esc(t.detail||t.state||'—')}</b></span><span>آدرس: <b style="direction:ltr;display:inline-block">${esc(t.addr||'—')}</b></span>${t.ports&&t.ports.length?`<span>پورت‌ها: <b>${esc(t.ports.join(', '))}</b></span>`:''}${t.route?`<span>مسیر: <b>${esc(t.route)}</b></span>`:t.remote_ip?`<span>سرور مقابل: <b>${esc(t.remote_ip)}</b></span>`:''}<span>ترافیک: <b>↓ ${fmtB(tr.bytes_in)} · ↑ ${fmtB(tr.bytes_out)}</b></span>${t.uptime?`<span>آپ‌تایم ۷ روز: <b>${esc(t.uptime.percent)}٪</b></span>`:''}</div>
  <div class="acts"><button class="s" onclick="tunAct('${n}','restart',${h})">ری‌استارت</button><button class="s" onclick="tunAct('${n}','stop',${h})">توقف</button><button class="s" onclick="tunAct('${n}','start',${h})">شروع</button><button class="s d" onclick="tunDel('${n}',${!!t.needs_pw},${h})">حذف</button></div></article>`}).join('')||'<div class="empty">هنوز تانلی نساخته‌اید.</div>'}
async function tunAct(n,a,h){try{await api('/tunnels/'+n+'/'+a+(h?'?node='+h:''),'POST');toast('انجام شد');tunLoad()}catch(e){toast(e.message,1)}}
async function tunDel(n,pwNeed,h){if(!confirm(`تانل ${n} حذف شود؟ (هر دو سمت تانل پاک می‌شود)`))return;let pw='';if(pwNeed){pw=prompt('یکی از دو سمت یک سرور دستی با SSH است؛ برای حذف آن سمت، رمز SSH را وارد کنید (خالی = فقط بقیه حذف شوند):');if(pw===null)return}
 try{const r=await api('/tunnels/'+n+(h?'?node='+h:''),'DELETE',{ssh_pass:pw});toast(r.warn||'حذف شد',!!r.warn);tunLoad()}catch(e){toast(e.message,1)}}
function tunSides(){const a=$('#tn_ir').value,b=$('#tn_kh').value,ssh=a==='ssh'||b==='ssh';
 $('#tn_sshw').style.display=ssh?'':'none';$('#tn_rl').textContent=a==='ssh'?'آی‌پی سرور ایران':'آی‌پی سرور خارج';
 for(const [id,o] of [['tn_ir',b],['tn_kh',a]]){const op=$('#'+id).querySelector('option[value=ssh]');if(op)op.disabled=o==='ssh'}
 $('#tn_same').style.display=a===b&&a!=='ssh'?'':'none'}
function tunNew(){
 const rp=8000+Math.floor(Math.random()*2000),nd=S.nodes||[];
 const opts=sel=>`<option value="local"${sel==='local'?' selected':''}>این سرور (پنل)</option>`+nd.map(n=>`<option value="node:${n.id}"${sel==='node:'+n.id?' selected':''}>نود: ${esc(n.name)} (${esc(n.address)})</option>`).join('')+`<option value="ssh"${sel==='ssh'?' selected':''}>سرور دیگر (با SSH)</option>`;
 const m=modal(`<h2>تانل جدید (BackPack)</h2><div id="tnF">
 <div class="g2"><div class="fg"><label>سرور ایران (سمتی که پورت‌ها روی آن باز می‌شوند)</label><select id="tn_ir" onchange="tunSides()">${opts('local')}</select></div>
 <div class="fg"><label>سرور خارج</label><select id="tn_kh" onchange="tunSides()">${opts(nd.length?'node:'+nd[0].id:'ssh')}</select></div></div>
 <div class="b bad" id="tn_same" style="display:none;margin-bottom:8px">سمت ایران و خارج نباید یک سرور باشند.</div>
 <div id="tn_sshw" style="display:none"><div class="g2"><div class="fg"><label id="tn_rl">آی‌پی سرور خارج</label><input id="tn_ip" dir="ltr" placeholder="1.2.3.4"></div><div class="fg"><label>پورت SSH</label><input id="tn_sp" dir="ltr" value="22"></div>
 <div class="fg"><label>یوزرنیم SSH (باید root باشد)</label><input id="tn_su" dir="ltr" value="root"></div><div class="fg"><label>رمز SSH</label><input id="tn_pw" type="password" dir="ltr" autocomplete="off"></div></div></div>
 <div class="g2"><div class="fg"><label>نام تانل</label><input id="tn_nm" dir="ltr" value="tun1"></div><div class="fg"><label>پورت تانل (روی سرور ایران)</label><input id="tn_tp" dir="ltr" value="${rp}"></div></div>
 <div class="fg"><label>پورت‌های عبوری (روی سرور ایران باز می‌شوند)</label><input id="tn_ports" dir="ltr" placeholder="443  یا  443,8443  یا  443=127.0.0.1:2096"><small>کاربران به این پورت‌های سرور ایران وصل می‌شوند و ترافیک به همان پورت روی سرور خارج می‌رسد.</small></div>
 <div class="fg" id="tn_myw"><label>آی‌پی عمومی سرور ایران (اختیاری)</label><input id="tn_my" dir="ltr"><small>خالی = خودکار: برای این سرور از دید سرور مقابل، برای نود آدرس خود نود.</small></div>
 <label class="chk"><span>عبور UDP هم فعال باشد (مثلاً برای وایرگارد)</span><input type="checkbox" id="tn_udp"></label>
 <small class="mut" style="display:block;margin-top:10px">نودها با کلید پنل وصل می‌شوند و رمز نمی‌خواهند. مراحل خودکار: اتصال ← بررسی نام و پورت ← نصب بک‌پک روی دو سرور ← ساخت کانفیگ و سرویس ← فایروال ← راه‌اندازی ← انتظار برای برقراری تانل.</small></div>
 <div class="mfoot"><button class="s" id="tn_c">بستن</button><button class="p" id="tn_s">شروع ساخت تانل</button></div>`);
 tunSides();
 m.querySelector('#tn_c').onclick=()=>{m.remove();tunLoad()};
 m.querySelector('#tn_s').onclick=async()=>{const g=i=>m.querySelector('#'+i);
  const b={iran:g('tn_ir').value,kharej:g('tn_kh').value,remote_ip:g('tn_ip').value.trim(),ssh_port:g('tn_sp').value,ssh_user:g('tn_su').value.trim(),ssh_pass:g('tn_pw').value,name:g('tn_nm').value.trim(),tunnel_port:g('tn_tp').value,ports:g('tn_ports').value,my_ip:g('tn_my').value.trim(),udp:g('tn_udp').checked};
  try{const r=await api('/tunnels','POST',b);tunProg(m,r.job)}catch(e){toast(e.message,1)}}}
function tunProg(m,job){const box=m.querySelector('#tnF');m.querySelector('#tn_s').remove();
 const loop=async()=>{if(!document.body.contains(m))return;let d;try{d=await api('/tunnels/job/'+job)}catch(e){toast(e.message,1);return}
  box.innerHTML=d.steps.map(s=>`<div class="stp ${s.s}"><i>${s.s=='ok'?'✔':s.s=='err'?'✖':s.s=='warn'?'!':'…'}</i><div>${esc(s.t)}${s.m?`<small>${esc(s.m)}</small>`:''}</div></div>`).join('')+
  (d.state=='done'?'<div class="b ok" style="margin-top:10px">تانل برقرار شد. به‌محض عبور ترافیک، وضعیتش «آنلاین» می‌شود.</div>':d.state=='warn'?'<div class="b warn" style="margin-top:10px">ساخته شد ولی هنوز وصل نشده؛ وضعیت را در لیست تانل‌ها دنبال کنید.</div>':d.state=='failed'?'<div class="b bad" style="margin-top:10px">ساخت تانل ناموفق بود و تغییرات برگردانده شد.</div>':'');
  if(d.state=='run')setTimeout(loop,1500);else tunLoad()};loop()}
/* ---------- نودها ---------- */
const nodName=id=>{if(!id)return 'این سرور';const n=(S.nodes||[]).find(x=>x.id==id);return n?n.name:'#'+id};
const NODF=[{k:'country',l:'کد دوحرفی کشور (اختیاری)',h:'مثلاً DE برای آلمان یا NL برای هلند'},{k:'name',l:'نام نود',h:'فقط یک برچسب است؛ هر وقت خواستید عوضش کنید.'},{k:'note',l:'توضیح / لوکیشن (اختیاری)',rtl:1},{k:'address',l:'آدرس نود (IP یا دامنه)',h:'همین آدرس برای SSH و برای لینک کلاینت‌ها استفاده می‌شود (مگر در اینباند «آدرس عمومی» دیگری بگذارید).'},{k:'ssh_port',l:'پورت SSH',t:'number'}];
function nodHTML(){
 const li=S.inbounds.filter(i=>!i.node_id),ids=new Set(li.map(i=>i.id)),lc=S.clients.filter(c=>c.links.some(l=>ids.has(l.inbound_id))).length;
 return `<div class="bar2"><span class="mut sm">هر نود یک سرور جداست؛ موقع ساخت اینباند VLESS نود را انتخاب می‌کنید و همه‌ی آن‌ها در یک لینک ساب جمع می‌شوند.</span><button class="p" onclick="nodNew()">+ نود جدید</button></div>
 <article class="card up"><div class="row"><h3>این سرور<small>نود اصلی (پنل)</small></h3><span class="b ok">آنلاین</span></div><div class="meta"><span>اینباندها: <b>${li.length}</b></span><span>کلاینت‌ها: <b>${lc}</b></span></div></article>`
 +(S.nodes||[]).map(n=>`<article class="card ${n.online?'up':''}"><div class="row"><h3>${flag(n.country)} ${esc(n.name)}<small>${esc(n.note)}</small>${n.xray_ver?` <span class="tag">Xray ${esc(n.xray_ver)}</span>`:''}</h3><span class="b ${n.online?'ok':'bad'}">${nodeState(n)}</span></div>
 <div class="meta"><span>تأخیر SSH <b>${n.latency==null?'—':n.latency+' ms'}</b></span><span>CPU <b>${n.cpu==null?'—':n.cpu+'%'}</b></span><span>RAM <b>${n.ram==null?'—':n.ram+'%'}</b></span><span>کاربر آنلاین <b>${fa(n.online_count)}</b></span></div>
 <div class="meta"><span>آدرس: <b style="direction:ltr;display:inline-block">${esc(n.address)}</b></span><span>SSH: <b style="direction:ltr;display:inline-block">${esc(n.ssh_user)}@:${n.ssh_port}</b></span><span>اینباندها: <b>${n.inbounds}</b></span><span>کلاینت‌ها: <b>${n.clients}</b></span>${!n.online&&n.error?`<span style="color:#f87171">${esc(n.error)}</span>`:''}</div>
 <div class="acts"><button class="s" onclick="nodNewInb(${n.id})">+ اینباند روی این نود</button><button class="s" onclick="nodEdit(${n.id})">ویرایش</button><button class="s" onclick="nodCheck(${n.id})">بررسی اتصال</button><button class="s d" onclick="nodDel(${n.id})">حذف</button></div></article>`).join('')
 +((S.nodes||[]).length?'':'<div class="empty">هنوز نودی اضافه نکرده‌اید. با «نود جدید» اطلاعات SSH سرور را بدهید؛ بقیه‌ی کارها خودکار انجام می‌شود.</div>')}
function nodNewInb(id){newInb({proto:'vless',node_id:String(id)})}
function nodEdit(id){const n=S.nodes.find(x=>x.id==id);formModal('ویرایش نود '+esc(n.name),NODF,{...n},true,o=>act(()=>api('/nodes/'+id,'PUT',o),'ذخیره شد'))}
async function nodCheck(id){try{toast('در حال بررسی…');await api('/nodes/'+id+'/check','POST');toast('اتصال به نود برقرار است');await load()}catch(e){toast(e.message,1);load()}}
async function nodDel(id){const n=S.nodes.find(x=>x.id==id);if(!confirm(n.inbounds?`نود «${n.name}» همراه با ${n.inbounds} اینباندش حذف شود؟ کلاینت‌ها از این اینباندها جدا می‌شوند.`:`نود «${n.name}» حذف شود؟`))return;
 try{const r=await api('/nodes/'+id+(n.inbounds?'?force=1':''),'DELETE');toast(r.warn||'حذف شد',!!r.warn);await load()}catch(e){toast(e.message,1)}}
function nodNew(){
 const m=modal(`<h2>نود جدید</h2><div id="ndF"><div class="g2"><div class="fg"><label>نام نود</label><input id="nd_nm" placeholder="مثلاً آلمان"></div><div class="fg"><label>توضیح / لوکیشن (اختیاری)</label><input id="nd_note"></div><div class="fg"><label>کد دوحرفی کشور (اختیاری)</label><input id="nd_country" dir="ltr" maxlength="2" placeholder="DE"></div>
 <div class="fg"><label>آی‌پی یا دامنه‌ی سرور نود</label><input id="nd_ip" dir="ltr" placeholder="1.2.3.4"></div><div class="fg"><label>پورت SSH</label><input id="nd_sp" dir="ltr" value="22"></div>
 <div class="fg"><label>یوزرنیم SSH (باید root باشد)</label><input id="nd_su" dir="ltr" value="root"></div><div class="fg"><label>رمز SSH</label><input id="nd_pw" type="password" dir="ltr" autocomplete="off"></div></div>
 <small class="mut" style="display:block;margin-top:10px">مراحل خودکار: اتصال SSH ← نصب کلید پنل روی نود (رمز ذخیره نمی‌شود و بعدش با کلید وصل می‌شود) ← نصب Xray-core ← ساخت سرویس ← ثبت نود.</small></div>
 <div class="mfoot"><button class="s" id="nd_c">بستن</button><button class="p" id="nd_s">شروع افزودن نود</button></div>`);
 m.querySelector('#nd_c').onclick=()=>{m.remove();load()};
 m.querySelector('#nd_s').onclick=async()=>{const g=i=>m.querySelector('#'+i);
  const b={country:g('nd_country').value.trim(),name:g('nd_nm').value.trim(),note:g('nd_note').value.trim(),address:g('nd_ip').value.trim(),ssh_port:g('nd_sp').value,ssh_user:g('nd_su').value.trim(),ssh_pass:g('nd_pw').value};
  try{const r=await api('/nodes','POST',b);nodProg(m,r.job)}catch(e){toast(e.message,1)}}}
function nodProg(m,job){const box=m.querySelector('#ndF');m.querySelector('#nd_s').remove();
 const loop=async()=>{if(!document.body.contains(m))return;let d;try{d=await api('/nodes/job/'+job)}catch(e){toast(e.message,1);return}
  box.innerHTML=d.steps.map(s=>`<div class="stp ${s.s}"><i>${s.s=='ok'?'✔':s.s=='err'?'✖':s.s=='warn'?'!':'…'}</i><div>${esc(s.t)}${s.m?`<small>${esc(s.m)}</small>`:''}</div></div>`).join('')+
  (d.state=='done'?'<div class="b ok" style="margin-top:10px">نود اضافه شد. حالا موقع ساخت اینباند VLESS می‌توانید آن را انتخاب کنید.</div>':d.state=='failed'?'<div class="b bad" style="margin-top:10px">افزودن نود ناموفق بود.</div>':'');
  if(d.state=='run')setTimeout(loop,1500);else load()};loop()}
/* ---------- اینباندها ---------- */
let groupFilter='all';
const groupById=id=>S.groups.find(g=>g.id===+id);
function groupOptions(id){
 return S.groups.map(g=>`<option value="${g.id}" ${g.id===id?'selected':''} ${!g.subscription_ids.length&&g.id!==id?'disabled':''}>${esc(g.name)} · ${fa(g.subscription_ids.length)} در ساب</option>`).join('')
}
function groupChips(ids){
 return ids.map(id=>S.inbounds.find(i=>i.id===id)).filter(Boolean).map(i=>`<span class="gpChip"><bdi>${esc(i.name)}</bdi> <small>${esc(i.awg?'AWG':i.proto.toUpperCase())}${!i.enabled?' · غیرفعال':i.exclude_sub?' · خارج ساب':''}</small></span>`).join('')
}
function showMembers(id){
 navTo('cli');groupFilter=String(id);render()
}
function groupsHTML(){
 return `<div class="bar2"><span class="mut">${fa(S.groups.length)} گروه</span><button class="p" onclick="groupEditor()">+ گروه جدید</button></div>
 <p class="mut">با ویرایش اینباندهای گروه، اعضا با به‌روزرسانی همان لینک ساب، فهرست جدید را دریافت می‌کنند.</p>
 <div class="gpGrid">${S.groups.map(g=>`<article class="pane gpCard">
 <div class="rr"><span class="gpIcon">${ico('group17',21)}</span><bdi>${esc(g.name)}</bdi><span class="spacer"></span><button class="raw link" title="کپی شناسه برای API" onclick="copy('${g.id}')">#${g.id} ${ico('copy',14)}</button></div>
 <div class="rr"><button class="raw link" onclick="showMembers(${g.id})">${fa(g.client_count)} عضو</button><span class="mut">${fa(g.inbound_ids.length)} اینباند · ${fa(g.subscription_ids.length)} در ساب</span></div>
 <div class="gpChips">${groupChips(g.inbound_ids)}</div>
 <div class="acts"><button class="s" onclick="groupEditor(${g.id})">ویرایش گروه</button><button class="s" onclick="showMembers(${g.id})">اعضا</button>
 <button class="s d" onclick="deleteGroup(${g.id})">حذف</button></div></article>`).join('')}</div>
 ${S.groups.length?'':`<div class="pane gpEmpty">${ico('group17',36)}<h3>اولین گروه را بسازید</h3><p class="mut">مثلاً «اروپا» را بسازید، اینباندهای دلخواه را تیک بزنید و هنگام ساخت کاربر همین گروه را انتخاب کنید.</p>
 ${S.inbounds.some(i=>acceptsClient(i)&&i.enabled&&!i.exclude_sub)?'':'<button class="s" onclick="navTo(\'inb\')">مدیریت اینباندها</button>'}</div>`}`
}
function deleteGroup(id){
 const g=groupById(id);
 if(g.client_count)return toast('ابتدا اعضا را منتقل یا از گروه خارج کنید',1);
 if(confirm('گروه «'+g.name+'» حذف شود؟ خود اینباندها باقی می‌مانند.'))act(()=>api('/groups/'+id,'DELETE'),'گروه حذف شد')
}
function groupEditor(id=0,resume=false){
 const g=groupById(id),old=g?.inbound_ids||[];
 const list=S.inbounds.filter(acceptsClient);
 const m=modal(`<h2>${g?'ویرایش گروه':'گروه جدید'}</h2><div class="fg"><label for="gName">نام گروه</label><input id="gName" maxlength="64" dir="auto" placeholder="مثلاً اروپا" value="${esc(g?.name||'')}"></div>
 <div class="rr"><h4>اینباندهای گروه</h4><span class="spacer"></span><small id="gCount"></small></div>
 <div class="fg"><input id="gSearch" type="search" placeholder="جستجوی نام، پروتکل یا نود"></div>
 <div class="gpList">${list.map(i=>`<label class="gpPick"><input type="checkbox" value="${i.id}" ${old.includes(i.id)?'checked':''} ${!i.enabled&&!old.includes(i.id)?'disabled':''}><span><bdi>${esc(i.name)}</bdi><small>${esc(i.awg?'AWG':i.proto.toUpperCase())} · ${esc(i.node_id?nodName(i.node_id):'سرور اصلی')} ${esc(i.remark||'')}</small></span>
 <small>${!i.enabled?'غیرفعال':i.exclude_sub?'خارج از ساب':'در ساب'}</small></label>`).join('')||'ابتدا یک اینباند قابل اتصال بسازید.'}</div>
 <p id="gImpact" class="mut"></p><div class="mfoot"><button class="s">انصراف</button><button class="p">ذخیره گروه</button></div>`);
 const picked=()=>Array.from(m.querySelectorAll('.gpPick input:checked'),e=>+e.value);
 const impact=()=>{
  const ids=picked(),added=ids.filter(i=>!old.includes(i)),removed=old.filter(i=>!ids.includes(i));
  m.querySelector('#gCount').textContent=fa(ids.length)+' انتخاب';
  m.querySelector('#gImpact').textContent=g?fa(g.client_count)+' عضو · '+fa(added.length)+' افزوده و '+fa(removed.length)+' حذف می‌شود. لینک ساب ثابت می‌ماند.':'حداقل یک اینباند فعال داخل ساب انتخاب کنید. پروکسی عمومی قابل انتخاب نیست.';
  return {ids,added,removed}
 };
 m.querySelector('#gSearch').oninput=e=>m.querySelectorAll('.gpPick').forEach(l=>l.style.display=l.textContent.toLowerCase().includes(e.target.value.trim().toLowerCase())?'':'none');
 m.onchange=impact;impact();
 m.querySelector('.mfoot .s').onclick=()=>m.remove();
 m.querySelector('.mfoot .p').onclick=async e=>{
  const btn=e.currentTarget,name=m.querySelector('#gName').value.trim(),{ids,added,removed}=impact();
  if(!name||!list.some(i=>ids.includes(i.id)&&i.enabled&&!i.exclude_sub))return toast('نام و حداقل یک اینباند فعال داخل ساب لازم است',1);
  if(g?.client_count&&(added.length||removed.length)&&!confirm(m.querySelector('#gImpact').textContent+' دسترسی به اینباندهای حذف‌شده قطع می‌شود. ادامه؟'))return;
  btn.disabled=true;
  try{
   const r=await api('/groups'+(id?'/'+id:''),id?'PUT':'POST',{name,inbound_ids:ids,revision:g?.revision,client_count:g?.client_count});
   m.remove();toast(r.warn||'گروه ذخیره شد',!!r.warn);await load();
   if(resume&&groupById(r.id))cliModal('کلاینت جدید',null,r.id)
  }catch(err){toast(err.message,1)}finally{btn.disabled=false}
 }
}
function clientGroupField(c,preset){
 const old=c?.group_id||preset;
 return `<div class="fg"><label for="clientGroup">گروه اشتراک</label><select id="clientGroup">
 ${c?`<option value="">${c.group_id?'خروج از گروه و حفظ اتصال‌های فعلی':'اتصال دستی قبلی'}</option>`:'<option value="">یک گروه انتخاب کنید</option>'}
 ${groupOptions(old)}</select><div id="groupPreview" class="gpChips"></div><small>با ویرایش گروه، ساب اعضا به‌روز می‌شود. تغییر گروه، اتصال‌های قبلی را با اعضای گروه جدید جایگزین می‌کند.</small></div>`
}


function inbHTML(){return `<div class="bar2"><span></span><button class="p" onclick="newInb()">+ اینباند جدید</button></div>`+
 (S.inbounds.map(i=>`<article class="card ${i.up?'up':''}"><div class="row"><h3>${esc(i.name)}<small>${esc(i.remark)}</small>${i.awg?' <span class="tag">AmneziaWG</span>':''}${i.proto==='mtproto'?' <span class="tag">Telegram · MTProto</span>':''}${i.proto==='l2tp'?' <span class="tag">L2TP/IPsec</span>':''}${i.proto==='ovpn'?' <span class="tag">OpenVPN</span>':''}${i.proto==='vless'?' <span class="tag">VLESS</span>':''}${i.proto==='ss'?' <span class="tag">Shadowsocks</span>':''}${i.proto==='trojan'?' <span class="tag">Trojan</span>':''}${(i.proto==='vless'||i.proto==='ss'||i.proto==='trojan')&&i.xcfg&&i.xcfg.custom_sub?' <span class="tag">ساب کاستوم</span>':''}${i.node_id?` <span class="tag">نود: ${esc(nodName(i.node_id))}</span>`:''}${i.exclude_sub?' <span class="tag">خارج از ساب</span>':''}${i.xcfg&&i.xcfg.exit?` <span class="tag">${esc(String(i.xcfg.exit).replace('tor:','Tor '))}</span>`:''}</h3>
 <span class="b ${i.enabled?(i.up?'ok':'warn'):''}">${i.enabled?(S.probe_pending?'در حال بررسی':i.up?'بالا':'پایین (خطا؟)'):'غیرفعال'}</span></div>
 <div class="meta"><span>پورت: <b>${i.proto==='mtproto'?i.port+'/tcp':i.proto==='l2tp'?'500, 4500/udp':i.proto==='ovpn'?i.port+'/'+esc(i.ovpn.transport):(i.proto==='vless'||i.proto==='ss'||i.proto==='trojan')?i.port+'/'+i.net:i.port+'/udp'}</b></span>${(i.proto==='mtproto'||i.proto==='vless'||i.proto==='ss'||i.proto==='trojan')?'':`<span>IPv4: <b>${esc(i.address4)}</b></span>`}${i.address6?`<span>IPv6: <b>${esc(i.address6)}</b></span>`:''}
 ${i.xcfg?.arvan_hosts?'<span class="tag">CDN آروان · '+esc(i.xcfg.arvan_hosts.split(',').length)+'</span>':''}<span>Endpoint: <b>${esc(i.endpoint||'(آدرس پنل)')}${i.endpoint_port?':'+i.endpoint_port:''}</b></span>${i.proto==='mtproto'?`<span>حالت: <b>${esc(i.mt.mode.toUpperCase())}</b></span>
 <span>${i.mt.access==='shared'?'لینک عمومی':'اختصاصی · '+fa(i.clients)+' کلاینت'}</span>
 <span>اتصال TCP هر کلید: <b>${i.mt.max_tcp?fa(i.mt.max_tcp):'نامحدود'}</b></span>`:`<span>DNS: <b>${esc(i.dns||'—')}</b></span>
 <span>MTU: <b>${i.mtu||'پیش‌فرض'}</b></span><span>کلاینت: <b>${i.clients}</b></span>
 ${i.proto==='l2tp'?`<span style="cursor:pointer" onclick="copy('${esc(i.psk)}')">IPsec PSK: <b>${esc(i.psk)}</b></span>`:i.proto==='ovpn'?`<span>رمزنگاری: <b>${esc(i.ovpn.cipher)}</b></span>${i.ovpn.tlscrypt?'<span>tls-crypt</span>':''}`:i.proto==='ss'?`<span>${esc(i.xcfg.ss_method)}</span><span>${esc(i.xcfg.ss_network)}</span>`:(i.proto==='vless'||i.proto==='trojan')?`<span>${esc(i.xcfg.transport)} + <b>${esc(i.xcfg.security)}</b></span>${i.xcfg.flow?`<span>${esc(i.xcfg.flow)}</span>`:''}${i.xcfg.security==='reality'?`<span style="cursor:pointer" onclick="copy('${esc(i.xcfg.reality_pub)}')">Public Key: <b>${esc((i.xcfg.reality_pub||'').slice(0,12))}…</b></span><span>SNI: <b>${esc((i.xcfg.server_names||'').split(',')[0])}</b></span>`:''}`:`<span style="cursor:pointer" onclick="copy('${esc(i.public_key)}')">کلید عمومی: <b>${esc(i.public_key.slice(0,12))}…</b></span>`}`}</div>
 <div class="acts"><button class="s" onclick="editInb(${i.id})">ویرایش</button>
 ${i.proto==='l2tp'?'':`<button class="s" onclick="cloneInb(${i.id})">ساخت مشابه</button>`}
 ${i.enabled&&i.proto==='mtproto'?`<button class="p" onclick="mtDetails(${i.id})">${i.mt.access==='shared'?'لینک، QR و آمار':'آمار پروکسی'}</button>`:''}
 ${i.enabled?`<button class="s" onclick="checkInbound15(${i.id},this)">بررسی سلامت</button>`:''}
 <button class="s" onclick="showConf(${i.id})">کانفیگ سرور</button>
 <button class="s" onclick="act(()=>api('/inbounds/${i.id}/restart','POST'),'ری‌استارت شد')">ری‌استارت</button>
 <button class="s" onclick="act(()=>api('/inbounds/${i.id}/toggle','POST'))">${i.enabled?'غیرفعال‌سازی':'فعال‌سازی'}</button>
 <button class="s d" onclick="delInb(${i.id},'${esc(i.name)}')">حذف</button></div></article>`).join('')||'<div class="empty">هنوز اینباندی نساخته‌اید. اول یکی بسازید، بعد کلاینت اضافه کنید.</div>')}
const OBF=[['jc','Jc (تعداد بسته‌های junk)','پیشنهادی ۴ تا ۱۲'],['jmin','Jmin (حداقل اندازه junk)',''],['jmax','Jmax (حداکثر اندازه junk)','باید از Jmin بزرگتر باشد'],
 ['s1','S1 (پدینگ بسته init)',''],['s2','S2 (پدینگ بسته response)','S1+56 نباید با S2 برابر باشد'],['s3','S3 (پدینگ cookie)','AWG 2.0 به بعد'],['s4','S4 (پدینگ transport)','AWG 2.0 به بعد'],
 ['h1','H1 (magic header)','عدد یا بازه low-high'],['h2','H2 (magic header)',''],['h3','H3 (magic header)',''],['h4','H4 (magic header)','بازه‌ها نباید هم‌پوشانی داشته باشند'],
 ['i1','I1 (بسته امضا)','اختیاری — مثال <r 100>'],['i2','I2 (بسته امضا)',''],['i3','I3 (بسته امضا)',''],['i4','I4 (بسته امضا)',''],['i5','I5 (بسته امضا)',''],
 ['hpk','HeaderProtectionKey','کلید base64 ۳۲ بایتی؛ روی سرور و کلاینت باید یکی باشد؛ خالی = خاموش'],['cpa','ContentPaddingAddition','عدد یا بازه، مثلا 13-28'],
 ['rekey_after','RekeyAfterTime (ثانیه)','مثلا 101-114'],['rekey_timeout','RekeyTimeout (ثانیه)','مثلا 3-6'],['reject_after','RejectAfterTime (ثانیه)','مثلا 166-241'],
 ['keepalive_timeout','KeepaliveTimeout (ثانیه)','مثلا 12-20'],['max_hs','MaxHandshakeAttempts','مثلا 15-21']];
const AWG_FIELDS=[{s:'مبهم‌سازی AmneziaWG (ضد DPI)',tab:'AmneziaWG',p:'wg'},
 {p:'wg',k:'obf_enabled',l:'فعال‌سازی AmneziaWG برای این اینباند',t:'check',h:'سرور باید amneziawg-tools نصب داشته باشد و کلاینت‌ها اپ AmneziaWG بزنند؛ اپ WireGuard معمولی به این اینباند وصل نمی‌شود.'},
 {p:'wg',k:'obf_ver',l:'نسخه پارامترها برای ساخت خودکار',t:'select',opts:[['3','3.x — کامل (Header Protection + padding + تایمرها)'],['2','2.0 — S3/S4 + بازه H + I1'],['1','1.x — فقط Jc/Jmin/Jmax/S1/S2/H1-H4']]},
 {p:'wg',t:'btn',l:'ساخت دوباره پارامترها',on:'genObf()'},
 ...OBF.map(([k,l,h])=>({k:'o_'+k,l,h,p:'wg'}))];
const SCAN_HTML=`<div class="scan"><h4>اسکن دامنهٔ مناسب Reality</h4>
<small>از روی همین سرور، دامنه‌های دارای TLS 1.3 و h2 را تست می‌کند و کم‌پینگ‌ترین‌ها را نشان می‌دهد.</small>
<div class="srow"><button type="button" class="s" onclick="scanDests(0)">اسکن لیست پیشنهادی</button></div>
<div class="fg"><label>اسکن دامنه‌های دلخواه (هر خط یکی یا با کاما)</label><textarea id="scan_custom" spellcheck="false" style="min-height:70px;direction:ltr;text-align:left" placeholder="example.com&#10;www.example.org:443"></textarea></div>
<div class="srow"><button type="button" class="s" onclick="scanDests(1)">اسکن دامنه‌های دلخواه</button></div>
<div id="scan_out"></div></div>`;
let SCANNING=false;
async function scanDests(custom){if(SCANNING)return;const out=$('#scan_out');let body={};
 if(custom){const v=($('#scan_custom').value||'').trim();if(!v){toast('دامنه‌ای وارد نشده',1);return}body={domains:v}}
 SCANNING=true;out.innerHTML='<div class="mut">در حال اسکن… (ممکن است تا چند ده ثانیه طول بکشد)</div>';
 try{const r=await api('/vless/scan-dests','POST',body);
  if(!r.results.length){out.innerHTML=`<div class="mut">از ${r.scanned} دامنه، هیچ‌کدام مناسب Reality نبود.</div>`;return}
  out.innerHTML=`<div class="mut">${r.found} مناسب از ${r.scanned} دامنه — مرتب‌شده بر اساس کمترین پینگ</div>`+r.results.map(x=>`<div class="sr"><span class="d">${esc(x.dest)}</span><span class="ms">${x.ms}ms</span><span class="mut">${esc(x.tls)} · ${esc(x.alpn)}</span><button type="button" class="p" data-dest="${esc(x.dest)}" data-host="${esc(x.host)}">استفاده</button></div>`).join('');
  out.querySelectorAll('button[data-dest]').forEach(b=>b.onclick=()=>useDest(b.dataset.dest,b.dataset.host))
 }catch(e){out.innerHTML='';toast(e.message,1)}finally{SCANNING=false}}
function useDest(d,h){const a=$('#f_x_reality_dest'),s=$('#f_x_server_names');if(a)a.value=d;if(s)s.value=h;toast('Dest و SNI تنظیم شد: '+d)}
async function testDest(){try{const d=$('#f_x_reality_dest').value||'www.microsoft.com:443';toast('در حال تست…');const r=await api('/vless/check-dest?dest='+encodeURIComponent(d));toast(r.ok?`✔ ${r.tls} · ${r.alpn} · ${r.ms}ms — ${r.note}`:(r.error||`✘ ${r.tls||''} ${r.alpn||''} — ${r.note||''}`),!r.ok)}catch(e){toast(e.message,1)}}
async function genObf(){try{const r=await api('/obf/generate?v='+$('#f_obf_ver').value);for(const [k] of OBF){const e=$('#f_o_'+k);if(e)e.value=r[k]||''}$('#f_obf_enabled').checked=true;toast('پارامترهای جدید ساخته شد')}catch(e){toast(e.message,1)}}
const XFP=['chrome','firefox','safari','ios','android','edge','360','qq','random','randomized',''];
async function mtRotate(btn,id,iid){
 if(!confirm('لینک فعلی این پروکسی برای این کاربر باطل می‌شود. ادامه می‌دهید؟'))return;
 btn.disabled=true;const m=btn.closest('.ov');
 try{
  if(await act(()=>api('/clients/'+id+'/telegram/'+iid+'/rotate','POST',{}),'کلید پروکسی تغییر کرد')){
    m.remove();if(S?.clients.some(c=>c.id===id))subModal(id)
  }
 }finally{btn.disabled=false}
}
function mtButtons(info,qr=''){
 return `<div class="acts"><a class="btn" href="${esc(info.uri)}" rel="noreferrer">باز کردن در تلگرام</a>
 <button class="s" data-mt="${esc(info.link)}" onclick="copy(this.dataset.mt)">کپی لینک t.me</button>
 <button class="s" data-mt="${esc(info.uri)}" onclick="copy(this.dataset.mt)">کپی tg://</button>
 <button class="s" data-mt="${esc(info.secret)}" onclick="copy(this.dataset.mt)">کپی Secret</button></div>
 ${qr?`<details><summary>نمایش QR پروکسی</summary><img class="qr" src="${esc(qr)}" alt="Telegram QR"></details>`:''}`
}
async function mtDetails(id){
 const i=S.inbounds.find(x=>x.id===id);if(!i)return;
 const m=modal(`<h2>تلگرام · ${esc(i.name)}</h2><div id="mtInfo">در حال دریافت…</div>
 <div class="mfoot"><button class="s">بستن</button><button class="p">تازه‌سازی</button></div>`);
 m.querySelector('.mfoot .s').onclick=()=>m.remove();
 const refresh=async()=>{
  const box=m.querySelector('#mtInfo');
  try{
   const r=await api('/inbounds/'+id+'/telegram');
   box.innerHTML=(r.ready?`<p class="mut">آمار از آخرین راه‌اندازی پروکسی</p><div class="kv"><span>اتصال‌های فعلی TCP</span><b>${fa(r.connections)}</b><span>کلید فعال</span><b>${fa(r.users)}</b><span>آپلود کاربران</span><b>${fmtB(r.received)}</b><span>دانلود کاربران</span><b>${fmtB(r.sent)}</b></div>`:'<p class="mut">سرویس هنوز تأیید نشده است. از «بررسی سلامت» وضعیت آن را بررسی کنید.</p>')+
    (r.link?`<h4>لینک عمومی</h4><p class="mut">هر کس لینک را دارد می‌تواند استفاده کند. برای لغو دسترسی، کلید را در ویرایش عوض کنید.</p><pre class="cf">${esc(r.link)}</pre>${mtButtons(r,r.qr)}`:'<p class="mut">برای اتصال، این اینباند را به کلاینت اضافه کنید و لینک اختصاصی او را از بخش اشتراک بردارید.</p>')
  }catch(e){box.textContent=e.message}
 };
 m.querySelector('.mfoot .p').onclick=refresh;await refresh()
}
const mtForm=v=>Object.fromEntries(Object.entries(v||{}).map(([k,val])=>['m_'+k,val]));
const acceptsClient=i=>i.proto!=='mtproto'||i.mt?.access!=='shared';
const INB=[{s:'اصلی',tab:'پایه'},
 {k:'proto',l:'پروتکل',t:'select',opts:[['wg','WireGuard'],['mtproto','Telegram Proxy — MTProto (عمومی یا اختصاصی)'],['l2tp','L2TP/IPsec — برای مودم، روتر و گوشی (بدون نیاز به اپ)'],['ovpn','OpenVPN — اپ OpenVPN، مودم و روتر (UDP/TCP)'],['vless','VLESS — Xray (Reality / TLS / WS / gRPC / xHTTP / mKCP)'],['ss','Shadowsocks — Xray (۲۰۲۲ و AEAD؛ TCP/UDP)'],['trojan','Trojan — Xray (TLS / Reality / WS / gRPC / xHTTP / mKCP)']],lock:1,h:'پروتکل بعد از ساخت اینباند قابل تغییر نیست. از L2TP فقط یک اینباند می‌شود ساخت.'},
 {k:'node_id',l:'نود (سروری که این اینباند روی آن ساخته می‌شود)',t:'select',p:'vless ss trojan',lock:1,opts:()=>[['0','این سرور (پنل اصلی)'],...(S.nodes||[]).map(n=>[String(n.id),esc(n.name)+' — '+esc(n.address)])],h:'بعد از ساخت قابل تغییر نیست. روی نود، گواهی «پنل» عیناً به نود کپی می‌شود و مسیر «فایل گواهی» باید روی خود نود باشد. لینک کلاینت‌ها به آدرس همان نود می‌رود.'},
 {k:'name',l:'نام اینباند',h:'مثل wg0 یا l2tp — حداکثر ۱۵ حرف انگلیسی'},{k:'remark',l:'توضیح',rtl:1},
 {k:'port',l:'پورت',t:'number',p:'wg ovpn vless ss trojan mtproto',h:'وایرگارد UDP است؛ OpenVPN پیش‌فرض 1194 (برای عبور از فیلتر می‌توانید TCP/443 بگذارید)'},{k:'address4',l:'آدرس سرور IPv4 / ساب‌نت',ph:'10.8.0.1/24',p:'wg l2tp ovpn',h:'در L2TP: آی‌پی گیت‌وی داخل VPN؛ بقیه‌ی رنج به کلاینت‌ها داده می‌شود'},
 {t:'html',p:'mtproto',html:'<div class="card"><b>Telegram · MTProto</b><p class="mut">حالت پیش‌فرض اختصاصی است. برای ساخت لینک عمومی، تب «تلگرام» را باز کنید. در تب «اتصال» آدرس عمومی و پورت لینک را تنظیم کنید. نصب هسته در اولین اجرا انجام می‌شود.</p></div>'},
 {k:'psk',l:'کلید IPsec (Pre-shared key)',p:'l2tp',h:'همه‌ی کلاینت‌ها همین کلید را در مودم/روتر وارد می‌کنند. پورت‌های UDP ‏500 و 4500 را در فایروال باز کنید.'},
 {k:'address6',l:'آدرس سرور IPv6 (اختیاری)',ph:'fd42:42:0::1/64',h:'خالی = بدون IPv6',p:'wg'},
 {k:'private_key',l:'کلید خصوصی سرور',h:'خالی = ساخت خودکار (در ویرایش: خالی = بدون تغییر)',p:'wg'},
 {k:'regen_keys',l:'ساخت دوباره کلید سرور / CA (کلاینت‌ها باید کانفیگ جدید بگیرند)',t:'check',edit:1,p:'wg ovpn vless ss trojan'},
 {k:'x_exit',l:'خروجی ترافیک (لوکیشن)',t:'select',p:'vless ss trojan',w:'node_id=0',opts:()=>[['','مستقیم از همین سرور (پیش‌فرض)'],['warp','Cloudflare WARP • TCP'],...torC().map(([c,n,f])=>['tor:'+c,`${f} Tor — خروج از ${n}`])],h:'Tor: ترافیک کاربران از شبکهٔ Tor و با آی‌پی خروجی همان کشور می‌رود (روی همین سرور، بدون سرور دیگر). فقط TCP کار می‌کند (UDP/QUIC بلاک می‌شود) و سرعت کمتر/پینگ بیشتر است. برای دیدن پینگ کشورها به تب «Tor» بروید.'},
 {s:'پروکسی تلگرام',tab:'تلگرام',p:'mtproto'},
 {k:'m_access',l:'نوع دسترسی',t:'select',lock:1,opts:[['personal','اختصاصی · یک کلید برای هر کلاینت'],['shared','عمومی · یک لینک مشترک']],h:'پس از ساخت ثابت است. برای فروش اشتراک، حالت اختصاصی را انتخاب کنید.'},
 {t:'html',w:'m_access=personal',html:'<p class="mut">از بخش کلاینت‌ها کاربر اضافه کنید. لینک و QR در اشتراک او ظاهر می‌شود. تغییر کلیدها اتصال‌های این پروکسی را لحظه‌ای قطع می‌کند.</p>'},
 {k:'m_secret',l:'Secret پایهٔ عمومی (اختیاری)',t:'password',ph:'32 hex',w:'m_access=shared',h:'بدون پیشوند dd یا ee. خالی در ساخت یعنی کلید تصادفی و در ویرایش یعنی حفظ کلید فعلی. برای همهٔ افراد یک لینک صادر می‌شود و حجم و انقضای فردی ندارد.'},
 {k:'m_rotate',l:'کلید عمومی جدید بساز و لینک قبلی را باطل کن',t:'check',edit:1,w:'m_access=shared'},
 {k:'m_mode',l:'حالت اتصال',t:'select',opts:[['secure','Secure · dd'],['tls','Fake TLS · ee'],['classic','Classic · 32 hex']],h:'بعد از تغییر حالت یا دامنه، لینک تازه را به کاربران بدهید.'},
 {k:'m_domain',l:'دامنهٔ Fake TLS',w:'m_mode=tls',ph:'www.example.org',h:'فقط نام دامنه، بدون https یا پورت. این گزینه با آدرس عمومی سرور و گواهی پنل متفاوت است.'},
 {k:'m_ad_tag',l:'تگ اسپانسر (اختیاری)',ph:'32 hex',h:'تگ دریافتی از @MTProxyBot. وارد کردن آن مسیر واسط تلگرام را فعال می‌کند. نمایش اسپانسر به تلگرام بستگی دارد.'},
 {k:'m_max_tcp',l:'حداکثر اتصال TCP برای هر کلید',t:'number',h:'۰ یعنی بدون محدودیت. هر دستگاه می‌تواند چند اتصال بسازد. این عدد تعداد دستگاه نیست.'},
 {s:'شبکهٔ پروکسی',tab:'شبکه',p:'mtproto'},
 {k:'m_listen',l:'آدرس محلی گوش‌دادن',ph:'0.0.0.0',h:'0.0.0.0 برای همهٔ IPv4ها، :: برای IPv6 یا آدرس یکی از رابط‌های این سرور.'},
 {k:'m_dual',l:'هم‌زمان روی IPv4 و IPv6 گوش بده',t:'check',h:'نیازمند IPv6 فعال و آدرس 0.0.0.0'},
 {k:'m_prefer_ipv6',l:'ترجیح IPv6 برای ارتباط خروجی تلگرام',t:'check'},
 {k:'m_proxy_protocol',l:'دریافت PROXY Protocol از پراکسی محلی',t:'check',h:'فقط برای 127.0.0.1 یا ::1 با واسط محلی تنظیم‌شده. در این حالت اتصال مستقیم کار نمی‌کند.'},
 {k:'m_handshake',l:'مهلت شروع ارتباط کلاینت (۳ تا ۶۰ ثانیه)',t:'number'},
 {k:'m_connect',l:'مهلت اتصال به تلگرام (۲ تا ۶۰ ثانیه)',t:'number'},
 {k:'m_read',l:'مهلت خواندن از تلگرام (۱۰ تا ۳۶۰۰ ثانیه)',t:'number'},
 {k:'m_keepalive',l:'Keepalive کلاینت (۱۵ تا ۷۲۰۰ ثانیه)',t:'number'},
 {k:'m_ack',l:'مهلت تأیید داده (۱۰ تا ۳۶۰۰ ثانیه)',t:'number'},
 {s:'اتصال کلاینت‌ها',tab:'اتصال'},
 {k:'endpoint',l:'آدرس عمومی سرور (Endpoint)',h:'IP یا دامنه. خالی = همان آدرسی که پنل با آن باز شده'},
 {k:'endpoint_port',l:'پورت Endpoint',t:'number',h:'۰ = همان پورت listen (برای پورت‌فوروارد/NAT/CDN). در VLESS/Shadowsocks: پورتی که داخل لینک کلاینت می‌آید',p:'wg ovpn vless ss trojan mtproto'},
 {k:'dns',l:'DNS کلاینت',ph:'1.1.1.1, 1.0.0.1',p:'wg l2tp ovpn'},{k:'client_mtu',l:'MTU کلاینت',t:'number',h:'۰ = همان MTU سرور',p:'wg'},
 {k:'client_allowed_ips',l:'AllowedIPs کلاینت',h:'0.0.0.0/0, ::/0 = تمام ترافیک از تونل',p:'wg'},
 {k:'client_keepalive',l:'PersistentKeepalive (ثانیه)',t:'number',h:'۰ = خاموش، ۲۵ = پیشنهادی پشت NAT',p:'wg'},
 {k:'use_psk',l:'PresharedKey جداگانه برای هر کلاینت (امنیت بیشتر)',t:'check',p:'wg'},
 {k:'exclude_sub',l:'حذف از اشتراک‌ها (کلاینت‌ها این اینباند را در لینک ساب نمی‌بینند)',t:'check'},
 {k:'x_custom_sub',l:'می‌خوای کانفیگ‌های این اینباند توی «ساب کاستوم» باشه؟ (کانفیگ کامل JSON مثل v2rayNG، به‌جای لینک)',t:'check',sw:1,p:'vless ss trojan',h:'روشن: این اینباند از ساب معمولی خارج می‌شود و کانفیگ‌هایش (JSON کامل Xray با پراکسی محلی 10808/10809) در لینک جداگانهٔ «ساب کاستوم» هر کلاینت می‌آید (آدرس: ساب/custom). خاموش: لینک عادی پروتکل در ساب معمولی.'},
 {s:'تنظیمات OpenVPN',tab:'OpenVPN',p:'ovpn'},
 {k:'v_transport',l:'ترنسپورت',t:'select',p:'ovpn',opts:[['udp','UDP — سریع‌تر (پیشنهادی)'],['tcp','TCP — برای شبکه‌های محدود، مثلاً پورت 443']]},
 {k:'v_cipher',l:'رمزنگاری دیتا',t:'select',p:'ovpn',opts:[['AES-256-GCM','AES-256-GCM (پیشنهادی)'],['AES-128-GCM','AES-128-GCM'],['CHACHA20-POLY1305','CHACHA20-POLY1305 (موبایل/مودم بدون AES سخت‌افزاری)'],['AES-256-CBC','AES-256-CBC (قدیمی)'],['AES-128-CBC','AES-128-CBC (قدیمی)']]},
 {k:'v_keytype',l:'نوع کلید گواهی‌ها',t:'select',p:'ovpn',opts:[['ec','EC prime256v1 — سبک و سریع'],['rsa','RSA 2048 — سازگار با دستگاه‌های قدیمی']],h:'روی اینباند موجود فقط با «ساخت دوباره کلید» اعمال می‌شود.'},
 {k:'v_tlscrypt',l:'tls-crypt (پنهان‌سازی هندشیک و مقاومت در برابر DPI/پروب)',t:'check',p:'ovpn'},
 {k:'v_redirect',l:'تمام ترافیک کلاینت از VPN عبور کند (redirect-gateway)',t:'check',p:'ovpn'},
 {k:'v_routes',l:'مسیرهای اضافه برای کلاینت (CIDR، با کاما)',p:'ovpn',ph:'192.168.1.0/24',h:'اگر بالا فعال نیست، فقط همین شبکه‌ها از VPN می‌روند.'},
 {k:'v_legacy',l:'سازگاری با کلاینت‌های قدیمی (OpenVPN 2.3 و مودم‌های قدیمی: ncp-ciphers)',t:'check',p:'ovpn'},
 {k:'v_extra_server',l:'دستورات اضافه سرور (هر خط یک دستور)',t:'textarea',p:'ovpn',h:'دستورات خطرناک مثل script-security/up/plugin مسدودند.'},
 {k:'v_extra_client',l:'دستورات اضافه کلاینت (هر خط یک دستور)',t:'textarea',p:'ovpn',h:'مثلاً: compress / tun-mtu / http-proxy'},
 {s:'تنظیمات Shadowsocks (Xray-core)',tab:'Shadowsocks',p:'ss'},
 {k:'x_ss_method',l:'متد رمزنگاری',t:'select',p:'ss',opts:[['2022-blake3-aes-128-gcm','2022-blake3-aes-128-gcm (پیشنهادی؛ چندکاربره)'],['2022-blake3-aes-256-gcm','2022-blake3-aes-256-gcm (چندکاربره)'],['aes-256-gcm','aes-256-gcm (AEAD قدیمی؛ سازگاری بالا)'],['aes-128-gcm','aes-128-gcm (AEAD قدیمی)'],['chacha20-ietf-poly1305','chacha20-ietf-poly1305 (AEAD قدیمی؛ مناسب موبایل)'],['xchacha20-ietf-poly1305','xchacha20-ietf-poly1305 (AEAD قدیمی)']],h:'روی اینباندی که کلاینت دارد قابل تغییر نیست. در متدهای 2022 کلید سرور خودکار ساخته می‌شود و هر کلاینت کلید مخصوص خودش را دارد؛ لینک ss:// همه را داخل خودش دارد.'},
 {k:'x_ss_network',l:'شبکه',t:'select',p:'ss',opts:[['tcp,udp','TCP + UDP (پیشنهادی)'],['tcp','فقط TCP'],['udp','فقط UDP']],h:'هر دو پورت (TCP و UDP) در فایروال باز می‌شوند (اگر «قوانین فایروال خودکار» روشن باشد).'},
 {s:'تنظیمات VLESS / Trojan (Xray-core)',tab:'VLESS / Trojan',p:'vless trojan'},
 {k:'x_transport',l:'ترنسپورت (Network)',t:'select',p:'vless trojan',opts:[['tcp','TCP (RAW) — با Reality/Vision بهترین حالت'],['ws','WebSocket — پشت CDN'],['grpc','gRPC'],['httpupgrade','HTTPUpgrade'],['xhttp','xHTTP (SplitHTTP) — جدیدترین'],['kcp','mKCP (UDP)']]},
 {k:'x_security',l:'امنیت (Security)',t:'select',p:'vless trojan',opts:[['reality','Reality — بدون نیاز به دامنه و گواهی (پیشنهادی)'],['tls','TLS — با دامنه و گواهی'],['none','بدون رمزنگاری (فقط پشت CDN/پروکسی)']],h:'Reality فقط با TCP، gRPC و xHTTP کار می‌کند؛ mKCP فقط بدون امنیت.'},
 {k:'x_flow',l:'Flow',t:'select',p:'vless',w:'x_transport=tcp,x_security=tls|reality',opts:[['xtls-rprx-vision','xtls-rprx-vision (پیشنهادی)'],['','بدون flow']]},
 {k:'x_fp',l:'Fingerprint کلاینت (uTLS)',t:'select',p:'vless trojan',w:'x_security=tls|reality',opts:XFP.map(a=>[a,a||'بدون'])},
 {k:'x_packet_encoding',l:'Packet Encoding',t:'select',p:'vless',opts:[['','پیش‌فرض'],['xudp','xudp (پیشنهادی برای UDP/بازی)'],['packet','packet']]},
 {s:'Reality',tab:'Reality',p:'vless trojan',w:'x_security=reality'},
 {k:'x_reality_dest',l:'Dest (سایت مقصد برای Reality)',p:'vless trojan',w:'x_security=reality',ph:'www.microsoft.com:443',h:'سایتی که TLS 1.3 و h2 داشته باشد و در کشور شما فیلتر نباشد.'},
 {t:'btn',l:'تست Dest (TLS1.3 / h2)',on:'testDest()',p:'vless trojan',w:'x_security=reality'},
 {t:'html',p:'vless trojan',w:'x_security=reality',html:SCAN_HTML},
 {k:'x_server_names',l:'SNI ها (serverNames، با کاما)',p:'vless trojan',w:'x_security=reality',ph:'www.microsoft.com',h:'خالی = همان دامین Dest. اولین مورد در لینک کلاینت می‌آید.'},
 {k:'x_short_ids',l:'Short IDها (با کاما)',p:'vless trojan',w:'x_security=reality',h:'خالی = ساخت خودکار. hex زوج، ۲ تا ۱۶ کاراکتر.'},
 {k:'x_spider_x',l:'SpiderX',p:'vless trojan',w:'x_security=reality',ph:'/'},
 {k:'x_reality_priv',l:'کلید خصوصی Reality (اختیاری)',p:'vless trojan',w:'x_security=reality',h:'خالی = ساخت خودکار / بدون تغییر. کلید عمومی در کارت اینباند نمایش داده می‌شود.'},
 {s:'TLS',tab:'TLS',p:'vless trojan',w:'x_security=tls'},
 {k:'x_arvan_hosts',l:'دامنه‌های CDN آروان (اختیاری)',p:'vless trojan',t:'textarea',w:'x_security=tls',ph:'cdn.example.com, edge.example.com',h:'هر دامنه یک کانفیگ ساب روی ۴۴۳ می‌سازد. Host، SNI و Authority خالی باشند. برای لغو، دامنه‌ها را پاک کنید.'},
 {k:'x_tls_mode',l:'منبع گواهی',t:'select',p:'vless trojan',w:'x_security=tls',opts:[['panel','گواهی پنل (دامنهٔ ثبت‌شده در sepipanel)'],['files','فایل‌های گواهی روی سرور'],['self','خودامضا (برای تست/پشت CDN)']]},
 {k:'x_tls_cert',l:'مسیر fullchain.pem',p:'vless trojan',w:'x_security=tls,x_tls_mode=files',ph:'/etc/letsencrypt/live/example.com/fullchain.pem'},
 {k:'x_tls_key',l:'مسیر privkey.pem',p:'vless trojan',w:'x_security=tls,x_tls_mode=files',ph:'/etc/letsencrypt/live/example.com/privkey.pem'},
 {k:'x_sni',l:'SNI',p:'vless trojan',w:'x_security=tls',ph:'example.com',h:'خالی = آدرس سرور'},
 {k:'x_alpn',l:'ALPN (با کاما)',p:'vless trojan',w:'x_security=tls',ph:'h2,http/1.1'},
 {k:'x_min_ver',l:'حداقل نسخه TLS',t:'select',p:'vless trojan',w:'x_security=tls',opts:[['1.2','1.2'],['1.3','1.3'],['1.1','1.1'],['1.0','1.0']]},
 {k:'x_max_ver',l:'حداکثر نسخه TLS',t:'select',p:'vless trojan',w:'x_security=tls',opts:[['','پیش‌فرض هسته'],['1.3','1.3'],['1.2','1.2']]},
 {k:'x_resume_tls',l:'ازسرگیری نشست TLS',t:'check',p:'vless trojan',w:'x_security=tls'},
 {k:'x_reject_sni',l:'رد SNI ناشناخته (rejectUnknownSni)',t:'check',p:'vless trojan',w:'x_security=tls'},
 {k:'x_allow_insecure',l:'allowInsecure برای کلاینت قدیمی (ناامن)',t:'check',p:'vless trojan',w:'x_security=tls,x_tls_mode=files|panel'},
 {s:'جزئیات ترنسپورت',tab:'ترنسپورت',p:'vless trojan'},
 {k:'x_tcp_header',l:'Header TCP',t:'select',p:'vless trojan',w:'x_transport=tcp',opts:[['none','none'],['http','http (استتار HTTP)']]},
 {k:'x_path',l:'Path',p:'vless trojan',w:'x_transport=ws|httpupgrade|xhttp|tcp',ph:'/'},
 {k:'x_host',l:'Host',p:'vless trojan',w:'x_transport=ws|httpupgrade|xhttp|tcp',h:'برای WS/CDN معمولاً همان دامنه'},
 {k:'x_xhttp_mode',l:'حالت xHTTP',t:'select',p:'vless trojan',w:'x_transport=xhttp',opts:[['auto','auto'],['packet-up','packet-up'],['stream-up','stream-up'],['stream-one','stream-one']]},
 {k:'x_request_headers',l:'هدرهای سفارشی درخواست',t:'textarea',p:'vless trojan',w:'x_transport=ws|httpupgrade|xhttp',h:'هر خط مانند X-Region: eu. اطلاعات محرمانه ننویسید. برای انتقال همهٔ تنظیمات به کلاینت از ساب کاستوم استفاده کنید.'},
 {k:'x_heartbeatPeriod',l:'فاصلهٔ Heartbeat در WebSocket (ثانیه)',t:'number',p:'vless trojan',w:'x_transport=ws',h:'۰ یعنی پیش‌فرض هسته. در ساب کاستوم اعمال می‌شود.'},
 {k:'x_scMaxEachPostBytes',l:'حداکثر حجم هر POST (بایت)',t:'number',p:'vless trojan',w:'x_transport=xhttp',h:'صفر در گزینه‌های زیر یعنی پیش‌فرض هسته.'},
 {k:'x_scMinPostsIntervalMs',l:'حداقل فاصلهٔ POSTها (میلی‌ثانیه)',t:'number',p:'vless trojan',w:'x_transport=xhttp'},
 {k:'x_scMaxBufferedPosts',l:'حداکثر POST در صف سرور',t:'number',p:'vless trojan',w:'x_transport=xhttp'},
 {k:'x_serverMaxHeaderBytes',l:'حداکثر اندازهٔ هدر سرور (بایت)',t:'number',p:'vless trojan',w:'x_transport=xhttp'},
 {k:'x_service_name',l:'Service Name (gRPC)',p:'vless trojan',w:'x_transport=grpc',h:'خالی = تصادفی'},
 {k:'x_authority',l:'Authority (gRPC)',p:'vless trojan',w:'x_transport=grpc'},
 {k:'x_multi_mode',l:'Multi Mode (gRPC)',t:'check',p:'vless trojan',w:'x_transport=grpc'},
 {k:'x_kcp_header',l:'Header mKCP',t:'select',p:'vless trojan',w:'x_transport=kcp',opts:[['none','none'],['srtp','srtp'],['utp','utp'],['wechat-video','wechat-video'],['dtls','dtls'],['wireguard','wireguard']]},
 {k:'x_kcp_seed',l:'Seed (mKCP)',p:'vless trojan',w:'x_transport=kcp'},
 {s:'Fallback، Sniffing و مسیریابی',tab:'Sniffing و مسیر',p:'vless ss trojan'},
 {k:'x_fallback_rules',l:'قوانین Fallback',p:'vless trojan',w:'x_transport=tcp,x_security=tls',t:'fallbacks',h:'برای هر مقصد حداقل یکی از شرط‌های SNI، ALPN یا مسیر را مشخص کنید.'},
 {k:'x_fallback_dest',l:'مقصد پیش‌فرض Fallback',p:'vless trojan',w:'x_transport=tcp,x_security=tls',ph:'80 یا 127.0.0.1:8080',h:'درخواست‌های غیر VLESS/Trojan به این مقصد می‌روند (مثلاً یک وب‌سایت).'},
 {k:'x_fallback_xver',l:'Fallback xver (PROXY protocol)',t:'number',p:'vless trojan',w:'x_transport=tcp,x_security=tls'},
 {k:'x_sniffing',l:'تشخیص ترافیک (Sniffing)',t:'check',p:'vless ss trojan'},
 ...['http','tls','quic'].map(k=>({k:'x_sniff_'+k,l:'تشخیص '+k.toUpperCase(),t:'check',p:'vless ss trojan',w:'x_sniffing=1'})),
 {k:'x_metadata_only',l:'فقط فراداده (Metadata Only)',t:'check',p:'vless ss trojan',w:'x_sniffing=1',h:'محتوای بسته‌ها برای تشخیص پروتکل خوانده نمی‌شود.'},
 {k:'x_sniff_domains',l:'دامنه‌های مستثنا از Sniffing',p:'vless ss trojan',w:'x_sniffing=1',ph:'domain:example.org, full:a.example.org'},
 {k:'x_sniff_ips',l:'IP یا شبکه‌های مستثنا از Sniffing',p:'vless ss trojan',w:'x_sniffing=1',ph:'192.168.0.0/16, ::1'},
 {k:'x_route_only',l:'Route Only (فقط برای مسیریابی)',t:'check',p:'vless ss trojan',w:'x_sniffing=1'},
 {k:'x_block_bt',l:'مسدود کردن BitTorrent',t:'check',p:'vless ss trojan',h:'نیاز به Sniffing فعال دارد.'},
 {k:'x_block_private',l:'مسدود کردن آی‌پی‌های خصوصی/محلی (جلوگیری از دسترسی به شبکهٔ سرور)',t:'check',p:'vless ss trojan'},
 {k:'x_domain_strategy',l:'Domain Strategy خروجی',t:'select',p:'vless ss trojan',opts:[['AsIs','AsIs'],['UseIP','UseIP'],['UseIPv4','UseIPv4'],['UseIPv6','UseIPv6']]},
 {s:'تنظیمات سوکت سرور',tab:'سوکت',p:'vless ss trojan'},
 {k:'x_listen',l:'Listen',p:'vless ss trojan',ph:'0.0.0.0',h:'برای IPv6 هم: ::'},
 {k:'x_tfo',l:'TCP Fast Open',t:'check',p:'vless ss trojan'},
 {k:'x_v6only',l:'فقط IPv6',t:'check',p:'vless ss trojan',h:'نیازمند Listen روی آدرس IPv6 است.'},
 {k:'x_tcpMptcp',l:'TCP چندمسیره (MPTCP)',t:'check',p:'vless ss trojan',h:'به پشتیبانی سیستم‌عامل نیاز دارد.'},
 {k:'x_tcpKeepAliveIdle',l:'شروع KeepAlive پس از بی‌کاری (ثانیه)',t:'number',p:'vless ss trojan',h:'صفر در این بخش یعنی پیش‌فرض سیستم.'},
 {k:'x_tcpKeepAliveInterval',l:'فاصلهٔ KeepAlive (ثانیه)',t:'number',p:'vless ss trojan'},
 {k:'x_tcpUserTimeout',l:'مهلت تأیید دادهٔ TCP (میلی‌ثانیه)',t:'number',p:'vless ss trojan'},
 {k:'x_tcpMaxSeg',l:'حداکثر اندازهٔ قطعه TCP (MSS بر حسب بایت)',t:'number',p:'vless ss trojan'},
 {k:'x_extra_stream',l:'JSON اضافه برای streamSettings (پیشرفته)',t:'textarea',p:'vless trojan',h:'مثلاً {"sockopt":{"tcpKeepAliveIdle":300}} — با تنظیمات بالا ادغام می‌شود.'},
 {s:'پیشرفته (سرور)',tab:'پیشرفته'},

 {k:'mtu',l:'MTU اینترفیس سرور',t:'number',p:'wg l2tp ovpn',h:'۰ = پیش‌فرض (وایرگارد 1420، L2TP ‏1400، OpenVPN خودکار)'},
 {k:'table_',l:'Table',ph:'off | auto | عدد',h:'خالی = پیش‌فرض wg-quick',p:'wg'},{k:'fwmark',l:'FwMark',ph:'0xca6c | off',p:'wg'},
 {k:'auto_rules',l:'قوانین فایروال خودکار (در Xray و MTProto پورت باز می‌شود. برای بقیه NAT و فوروارد فعال می‌شود)',t:'check'},
 {k:'nat_iface',l:'اینترفیس خروجی اینترنت',ph:'خودکار',p:'wg l2tp ovpn'},
 {k:'pre_up',l:'PreUp (هر خط یک دستور)',t:'textarea',p:'wg'},{k:'post_up',l:'PostUp',t:'textarea',p:'wg'},
 {k:'pre_down',l:'PreDown',t:'textarea',p:'wg'},{k:'post_down',l:'PostDown',t:'textarea',p:'wg'},
 ...AWG_FIELDS];
function fallbackRow(r={}){
 const input=(k,label,ph)=>`<label>${label}<input data-rule="${k}" value="${esc(r[k])}" placeholder="${ph}" dir="ltr"></label>`;
 const sel=(k,label,opts)=>`<label>${label}<select data-rule="${k}">${opts.map(x=>`<option value="${x}" ${String(r[k])===x?'selected':''}>${x||'همه'}</option>`).join('')}</select></label>`;
 return `<div class="fallbackRow" style="border:1px solid var(--line);padding:12px;border-radius:14px;margin-block:10px">
 ${input('name','SNI','site.example')}${sel('alpn','ALPN',['','http/1.1','h2'])}${input('path','مسیر','/app')}
 ${input('dest','مقصد','127.0.0.1:8080')}${sel('xver','PROXY',['0','1','2'])}
 <button type="button" class="s" onclick="this.closest('.fallbackRow').remove()">حذف قانون</button></div>`
}
function collectFallbacks(e){
 return Array.from(e.children,row=>Object.fromEntries(Array.from(row.querySelectorAll('[data-rule]'),f=>[f.dataset.rule,f.value.trim()])))
}
function fieldHTML(f,v,edit){const h=fieldInner(f,v,edit);return (f.p||f.w)&&h?`<div ${f.p?`data-p="${f.p}"`:''} ${f.w?`data-w="${f.w}"`:''}>${h}</div>`:h}
function fieldInner(f,v,edit){
 if(f.s)return `<h4>${f.s}</h4>`;if(f.edit&&!edit)return '';if(f.t==='html')return f.html;if(f.t==='btn')return `<div class="fg"><button type="button" class="s" onclick="${f.on}">${f.l}</button></div>`;
 let val=v[f.k];if(val==null)val='';const id='f_'+f.k;const h=f.h?`<small>${f.h}</small>`:'';
 if(f.t==='fallbacks')return `<div class="fg"><label>${f.l}</label>${h}<div id="${id}">${(val||[]).map(fallbackRow).join('')}</div>
 <button type="button" class="s" onclick="this.previousElementSibling.insertAdjacentHTML('beforeend',fallbackRow())">+ افزودن قانون</button></div>`;
 if(f.t==='check')return `<div class="fg"><label class="chk${f.sw?' swl':''}"><input type="checkbox" ${f.sw?'class="sw"':''} id="${id}" ${val?'checked':''}> ${f.l}</label>${h}</div>`;
 if(f.t==='select')return `<div class="fg"><label>${f.l}</label><select id="${id}" ${f.lock&&edit?'disabled':''}>${(typeof f.opts==='function'?f.opts():f.opts).map(([a,b])=>`<option value="${a}" ${String(val)===a?'selected':''}>${b}</option>`).join('')}</select>${h}</div>`;
 if(f.t==='textarea')return `<div class="fg"><label>${f.l}</label><textarea id="${id}" spellcheck="false">${esc(val)}</textarea>${h}</div>`;
 return `<div class="fg"><label>${f.l}</label><input id="${id}" type="${f.t==='number'?'number':f.t||'text'}" value="${esc(val)}" placeholder="${esc(f.ph||'')}" ${f.rtl?'style="direction:rtl;text-align:right"':''}>${h}</div>`}
function collect(fields,edit){const o={};for(const f of fields){if(f.s||f.t==='btn'||f.t==='html'||(f.edit&&!edit))continue;const e=$('#f_'+f.k);const v=f.t==='fallbacks'?collectFallbacks(e):f.t==='check'?e.checked:e.value;if(f.k.startsWith('m_')){(o.mt=o.mt||{})[f.k.slice(2)]=v}else if(f.k.startsWith('o_')){(o.obf=o.obf||{})[f.k.slice(2)]=v}else if(f.k.startsWith('v_')){(o.ovpn=o.ovpn||{})[f.k.slice(2)]=v}else if(f.k.startsWith('x_')){(o.xcfg=o.xcfg||{})[f.k.slice(2)]=v }else o[f.k]=v}
 if(o.proto==='mtproto'){
  o.node_id=0;
  if(o.mt.access==='shared')o.exclude_sub=false;
  if(o.mt.access!=='shared'){delete o.mt.secret;delete o.mt.rotate}
 }else delete o.mt;
 return o}
function modal(html){const m=document.createElement('div');m.className='ov';m.innerHTML=`<div class="md">${html}</div>`;m.addEventListener('mousedown',e=>{if(e.target===m)m.remove()});document.body.appendChild(m);return m}
function tabbedHTML(fields,vals,edit){
 if(!fields.some(f=>f.s))return fields.map(f=>fieldHTML(f,vals,edit)).join('');
 const G=[];for(const f of fields){if(f.s)G.push({h:f,fs:[]});else if(G.length)G[G.length-1].fs.push(f);else G.push({h:{s:'اصلی'},fs:[f]})}
 const bar=G.map((g,i)=>`<button type="button" class="tb${i?'':' on'}" data-t="${i}" ${g.h.p?`data-p="${g.h.p}"`:''} ${g.h.w?`data-w="${g.h.w}"`:''}>${g.h.tab||g.h.s}</button>`).join('');
 return `<div class="tabs">${bar}</div>`+G.map((g,i)=>`<div class="tp" data-t="${i}" ${i?'hidden':''}>${g.fs.map(f=>fieldHTML(f,vals,edit)).join('')}</div>`).join('')}
function showTab(m,i){m.querySelectorAll('.tb').forEach(b=>b.classList.toggle('on',b.dataset.t==i));m.querySelectorAll('.tp').forEach(p=>p.hidden=p.dataset.t!=i)}
function formModal(title,fields,vals,edit,onSave){
 const m=modal(`<h2>${title}</h2>${vals.clone?'<p class="mut">نام و پورت جدید وارد کنید. کاربران، کلیدهای داخلی، هدرها و دستورات سفارشی کپی نمی‌شوند. آدرس‌ها و مسیر گواهی را بررسی کنید.</p>':''}${tabbedHTML(fields,vals,edit)}<div class="mfoot"><button class="s" id="mc">انصراف</button><button class="p" id="ms">${ic('save')}ذخیره</button></div>`);
 m.querySelector('#mc').onclick=()=>m.remove();
 m.querySelectorAll('.tb').forEach(b=>b.onclick=()=>showTab(m,b.dataset.t));
 const fixTab=()=>{const on=m.querySelector('.tb.on');if(on&&on.style.display==='none'){const f=[...m.querySelectorAll('.tb')].find(b=>b.style.display!=='none');if(f)showTab(m,f.dataset.t)}};
 const ps=m.querySelector('#f_proto');
 if(ps){const g=k=>m.querySelector('#f_'+k);const w={port:g('port')&&g('port').value,mtu:g('mtu')&&g('mtu').value};
   const DM={mtproto:{name:'telegram',port:'443'},wg:{name:g('name')&&g('name').value,port:w.port,mtu:w.mtu},l2tp:{name:'l2tp',mtu:'1400'},ovpn:{name:'ovpn',port:'1194',mtu:'0'},vless:{name:'vless',port:'443',x_security:'reality',x_flow:'xtls-rprx-vision'},ss:{name:'ss',port:'8388'},trojan:{name:'trojan',port:'443',x_security:'tls',x_flow:''}};let lastP=(vals.clone||vals.x_arvan_hosts)?ps.value:null;
   const val=k=>{const e=g(k);return e?(e.type==='checkbox'?(e.checked?'1':'0'):e.value):''};
   const okW=w=>!w||w.split(',').every(c=>{const [k,vs]=c.split('=');return vs.split('|').includes(val(k))});
   const ap=()=>{if(!edit&&ps.value!==lastP){lastP=ps.value;const d=DM[ps.value]||{};for(const k of ['name','port','mtu','x_security','x_flow']){const e=g(k);if(e&&d[k]!=null&&(k!=='name'||/^(wg\d*|l2tp|ovpn|vless|ss|trojan|telegram)$/.test(e.value)))e.value=d[k]}}
     m.querySelectorAll('[data-p],[data-w]').forEach(e=>e.style.display=((!e.dataset.p||e.dataset.p.split(' ').includes(ps.value))&&okW(e.dataset.w))?'':'none')};
   const ap2=()=>{ap();fixTab()};ps.onchange=ap2;m.addEventListener('change',ap2);ap2()}
 m.querySelector('#ms').onclick=async e=>{const btn=e.currentTarget;btn.disabled=true;try{if(await onSave(collect(fields,edit)))m.remove()}finally{btn.disabled=false}}}
function cloneInb(id){
 const i=S.inbounds.find(x=>x.id===id);
 if(!i||i.proto==='l2tp')return;
 const data={clone:true,proto:i.proto,name:'',port:'',endpoint_port:0};
 for(const k of ['node_id','remark','endpoint','dns','mtu','client_mtu','client_keepalive','client_allowed_ips','use_psk','exclude_sub','auto_rules','obf_enabled'])data[k]=i[k];
 for(const [prefix,obj] of [['o_',i.obf],['v_',i.ovpn],['x_',i.xcfg]]){
  for(const [k,v] of Object.entries(obj||{})){
   if(!['extra_server','extra_client','extra_stream','reality_priv','reality_pub','short_ids','request_headers'].includes(k))data[prefix+k]=v
  }
 }
 if(i.mt)Object.assign(data,mtForm(i.mt),{m_ad_tag:'',m_secret:'',m_rotate:false});
 newInb(data)
}
function newInb(pre={}){const d=S.defaults;formModal(pre.clone?'ساخت مشابه':'اینباند جدید',INB,{...d,...mtForm(d.mt),obf_ver:'3',proto:'wg',...Object.fromEntries(Object.entries(d.ovpn||{}).map(([k,v])=>['v_'+k,v])),...Object.fromEntries(Object.entries(d.xcfg||{}).map(([k,v])=>['x_'+k,v])),...pre},false,o=>act(()=>api('/inbounds','POST',o),'اینباند ساخته شد'))}
function editInb(id){const i=S.inbounds.find(x=>x.id==id);formModal('ویرایش اینباند '+esc(i.name),INB,{...i,...mtForm(i.mt),private_key:'',obf_ver:'3',...Object.fromEntries(Object.entries(i.obf||{}).map(([k,v])=>['o_'+k,v])),...Object.fromEntries(Object.entries(i.ovpn||{}).map(([k,v])=>['v_'+k,v])),...Object.fromEntries(Object.entries(i.xcfg||{}).map(([k,v])=>['x_'+k,v])),x_reality_priv:''},true,o=>act(()=>api('/inbounds/'+id,'PUT',o),'ذخیره شد'))}
function delInb(id,n){if(confirm(`اینباند ${n} و اتصال همه کلاینت‌هایش حذف شود؟`))act(()=>api('/inbounds/'+id,'DELETE'),'حذف شد')}
async function showConf(id){try{const r=await api('/inbounds/'+id+'/conf');const m=modal(`<h2>کانفیگ سرور</h2><pre class="cf">${esc(r.conf)}</pre><div class="mfoot"><button class="s" id="x">بستن</button></div>`);m.querySelector('#x').onclick=()=>m.remove()}catch(e){toast(e.message,1)}}
/* ---------- کلاینت‌ها ---------- */
const admName=id=>{const a=(S.admins||[]).find(x=>x.id==id);return a?a.username:'#'+id};
const dleft=e=>e?' ('+Math.max(0,Math.ceil((e-Date.now()/1000)/86400))+' روز مانده)':'';
function meCard(){const m=S.me;if(!m)return '';const u=m.used_bytes,pct=m.limit_bytes?Math.min(100,u*100/m.limit_bytes):0,st=STL[m.state]||[m.state,''];
 return `<div class="card ${m.state=='active'?'up':''}"><div class="row"><h3>${esc(m.name||m.username)}<small>حساب ادمین</small></h3><span class="b ${st[1]}">${st[0]}</span></div><div class="pg"><i style="width:${pct}%"></i></div>
 <div class="meta"><span>حجم مصرفی: <b>${fmtB(u)}</b> / <b>${m.limit_bytes?fmtB(m.limit_bytes):'نامحدود'}</b></span><span>باقی‌مانده: <b>${m.limit_bytes?fmtB(Math.max(0,m.limit_bytes-u)):'نامحدود'}</b></span>
 <span>انقضا: <b style="direction:rtl">${fmtD(m.expiry)}${dleft(m.expiry)}</b></span></div>
 ${m.state!='active'?'<div style="color:#f87171">حجم یا اعتبار حساب شما تمام شده؛ کلاینت‌های شما تا تمدید توسط مدیر غیرفعال‌اند.</div>':''}</div>`}
let CQ='',CP=1,CPS=20;
const rndName=()=>{const a='abcdefghjkmnpqrstuvwxyz23456789';return [...crypto.getRandomValues(new Uint8Array(8))].map(b=>a[b%a.length]).join('')};

function matchState(c,f){
 if(f==='all')return true;
 if(f==='online')return c.online;
 if(f==='soon')return near(c);
 if(f==='low')return crowded(c);
 return c.state===f
}
function cliFiltered(){
 const k=CQ.trim().toLowerCase();
 return S.clients.filter(c=>matchState(c,filterState)&&(groupFilter==='all'||String(c.group_id||0)===groupFilter)&&(isA()||CF==='all'||(CF==='0'?!c.owner_id:String(c.owner_id)===CF))&&
  (!k||[c.id,c.name,c.note,c.group_name,c.owner_id&&!isA()?admName(c.owner_id):'',...c.links.map(l=>l.ip4+' '+l.ib_name)].join(' ').toLowerCase().includes(k)))
}
const clientBy=id=>S.clients.find(c=>c.id===id);
function actionsFor(id){
 const c=clientBy(id);
 sheet([
  {label:'ویرایش مشخصات',key:'set',run:()=>editCli(id)},
  {label:'مدیریت اشتراک و کانفیگ‌ها',key:'api',run:()=>subModal(id)},
  {label:'تغییر حجم و زمان',key:'sta',run:()=>bulkDialog([id])},
  {label:c.enabled?'غیرفعال کردن':'فعال کردن',key:'cli',run:()=>act(()=>api('/clients/'+id+'/toggle','POST'))},
  {label:'ریست مصرف',run:()=>{if(confirm('مصرف این کاربر صفر شود؟'))act(()=>api('/clients/'+id+'/reset-traffic','POST'),'مصرف صفر شد')}},
  {label:'حذف کاربر',run:()=>delCli(id,c.name)}
 ],esc(c.name))
}
function cliRow(c){
 const used=c.up_bytes+c.down_bytes,pct=c.limit_bytes?Math.min(100,used*100/c.limit_bytes):0;
 const status=near(c)?'نزدیک انقضا':crowded(c)?'حجم کم':(STL[c.state]?.[0]||'غیرفعال');
 const col=c.state!=='active'?'var(--bad)':near(c)||crowded(c)?'var(--warn)':'var(--ok)';
 const label=[...new Set(c.links.map(l=>({wg:'WireGuard',ovpn:'OpenVPN',ss:'Shadowsocks'}[l.proto]||l.proto.toUpperCase())))].join(' · ');
 const days=userDays(c),id=c.id;
 return `<div class="pane client13" style="--col:${col};--c:${colors[id%4]}"><div class="rr">
 ${selecting?`<input class="pick" type="checkbox" aria-label="انتخاب کاربر" onchange="choose(${id},this.checked)" ${chosen.has(id)?'checked':''}>`:''}
 <div class="initial ${c.online?'online':''}" title="${c.online?'آنلاین':'آفلاین'}">${esc(c.name.slice(0,1).toUpperCase())}</div>
 <button class="identity raw" onclick="editCli(${id})"><bdi>${esc(c.name)}</bdi><small dir="auto">${c.group_name?'گروه '+esc(c.group_name)+' · ':''}${esc(label||'#'+id)}</small></button>
 <span class="spacer"></span><span class="pill">${esc(status)}</span>
 <button class="raw" aria-label="گزینه‌های کاربر" onclick="actionsFor(${id})">${ico('ellipsis-vertical',18)}</button></div>
 ${(c.note||c.owner_id&&!isA())?`<div class="note13">${!isA()&&c.owner_id?esc(admName(c.owner_id))+' · ':''}${esc(c.note||'')}</div>`:''}
 <div class="rr quota"><span title="${fmtD(c.expiry)}">${ico('calendar-days',15)}${days==null?'بدون انقضا':days>0?fa(days)+' روز مانده':'پایان اشتراک'}</span>
 <b dir="ltr">${fmtB(used)} <small>/ ${c.limit_bytes?fmtB(c.limit_bytes):'∞'}</small></b></div>
 <div class="bar13"><i style="background:${pct>=90?col:colors[0]};width:${pct}%"></i></div>
 <div class="quick"><button class="raw" onclick="copy(clientBy(${id}).sub_url)">${ico('link-2',17)} کپی ساب</button><i></i>
 <button class="raw" onclick="bulkDialog([${id}])">${ico('calendar-plus',16)} تمدید</button><i></i>
 <button class="raw" onclick="subModal(${id})">${ico('qr-code',16)} کد QR</button></div></div>`
}
function choose(id,value){
 if(value&&chosen.size>=100){toast('حداکثر ۱۰۰ کاربر',1);redrawList();return}
 if(value)chosen.add(id);else chosen.delete(id);
 $('#chosenCount').textContent=fa(chosen.size)
}
function pickPage(){
 const users=cliFiltered().slice((CP-1)*CPS,CP*CPS);
 if(new Set([...chosen,...users.map(c=>c.id)]).size>100)return toast('حداکثر ۱۰۰ کاربر',1);
 users.forEach(c=>chosen.add(c.id));redrawList()
}
function redrawList(){ $('#clist').innerHTML=cliList() }
function bulkDialog(ids){
 if(!ids.length)return toast('ابتدا کاربر انتخاب کنید',1);
 const list=ids.map(clientBy);
 if(list.includes(undefined))return toast('فهرست تغییر کرده، دوباره انتخاب کنید',1);
 const m=modal(`<h2>مدیریت ${fa(ids.length)} کاربر</h2><p class="mut listNames">${list.map(c=>esc(c.name)).join('، ')}</p>
 <div class="fg"><label>عملیات</label><select id="action13">
 <option value="renew">افزودن روز به اعتبار</option><option value="add">افزایش حجم (GB)</option><option value="set">تعیین سقف جدید (GB)</option>
 <option value="enable">فعال کردن</option><option value="disable">غیرفعال کردن</option>
 <option value="group">انتقال به گروه</option><option value="ungroup">خروج از گروه با حفظ اتصال‌ها</option>
 ${isA()||list.some(c=>c.group_id)?'':'<option value="attach">اتصال به اینباندها</option><option value="detach">جداسازی از اینباندها</option>'}</select></div>
 <div class="fg" id="qty13"><label>مقدار برای هر کاربر</label><input type="number" min="0.001" step="any" value="30" dir="ltr"></div>
 <div id="targets14" hidden><div class="fg"><label>اینباندها</label>
 ${isA()?'':S.inbounds.filter(acceptsClient).map(i=>`<label class="chk"><input type="checkbox" value="${i.id}" data-on="${+!!i.enabled}">${esc(i.name)} · ${esc(i.awg?'AWG':i.proto.toUpperCase())}${i.enabled?'':' (غیرفعال)'}</label>`).join('')||'اینباندی ثبت نشده'}</div></div>
 <div class="fg" id="groupBulk" hidden><label>گروه مقصد</label><select><option value="">انتخاب گروه</option>${groupOptions(null)}</select></div>
 <p class="mut" id="hint13"></p>
 <div class="mfoot"><button class="s">انصراف</button><button class="p">بررسی و تأیید</button></div>`);
 const sel=m.querySelector('select'),inp=m.querySelector('input'),submit=m.querySelector('.p');
 const hints={renew:'تمدید از پایان اشتراک یا برای منقضی‌ها از امروز محاسبه می‌شود. کاربران بدون انقضا را انتخاب نکنید.',add:'این مقدار به سقف فعلی اضافه می‌شود. کاربران نامحدود را انتخاب نکنید.',set:'این مقدار جایگزین سقف قبلی، حتی برای کاربران نامحدود، می‌شود. مصرف صفر نمی‌شود.',enable:'کاربر باید اعتبار و حجم باقی‌مانده داشته باشد.',disable:'دسترسی کاربران انتخاب‌شده قطع خواهد شد.'};
 const targets=m.querySelector('#targets14');
 const gb=m.querySelector('#groupBulk'),dest=gb.querySelector('select');
 hints.group='اتصال‌های خارج از گروه مقصد حذف می‌شوند. لینک ساب و کلید اتصال‌های مشترک حفظ می‌شوند.';
 hints.ungroup='اتصال‌های فعلی باقی می‌مانند و دیگر از تغییرات گروه پیروی نمی‌کنند.';
 hints.attach='کاربران به اینباندهای فعال انتخاب‌شده اضافه می‌شوند. اتصال‌های قبلی تغییری نمی‌کنند.';
 hints.detach='اتصال و کلید مختص آن حذف می‌شود. هر کاربر باید حداقل یک اینباند فعال دیگر داشته باشد.';
 sel.onchange=()=>{gb.hidden=sel.value!=='group';targets.hidden=!['attach','detach'].includes(sel.value);
 targets.querySelectorAll('input').forEach(e=>{e.checked=false;e.disabled=sel.value==='attach'&&e.dataset.on==='0'});
 m.querySelector('#qty13').hidden=!['renew','add','set'].includes(sel.value);m.querySelector('#hint13').textContent=hints[sel.value];inp.value=sel.value==='renew'?30:''};
 sel.onchange();
 m.querySelector('.s').onclick=()=>m.remove();
 submit.onclick=async()=>{
  const action=sel.value,amount=inp.value,needs=['renew','add','set'].includes(action);
  if(action==='group'&&!dest.value)return toast('یک گروه انتخاب کنید',1);
  if(needs&&!(+amount>0))return toast('مقدار مثبت وارد کنید',1);
  const picked=Array.from(targets.querySelectorAll('input:checked'));
  if(!targets.hidden&&!picked.length)return toast('اینباند را انتخاب کنید',1);
  const inbound_ids=picked.map(e=>+e.value);
  if(!confirm(sel.selectedOptions[0].text+' '+(action==='group'?dest.selectedOptions[0].text:needs?amount:picked.map(e=>e.parentElement.textContent).join('، '))+' برای '+fa(ids.length)+' کاربر اعمال شود؟'))return;
  submit.disabled=true;
  try{
   const r=await api('/clients/bulk','POST',{action,ids,amount,inbound_ids,group_id:action==='group'?+dest.value:null});
   chosen.clear();selecting=false;m.remove();toast(r.warn||'تغییرات ذخیره شد',!!r.warn);await load()
  }catch(e){toast(e.message,1)}finally{submit.disabled=false}
 }
}


function pager(total){const pages=Math.max(1,Math.ceil(total/CPS)),nums=[];
 for(let i=1;i<=pages;i++){if(i==1||i==pages||Math.abs(i-CP)<=1)nums.push(i);else if(nums[nums.length-1]!=='…')nums.push('…')}
 const nav=pages>1?`<button class="s" ${CP<=1?'disabled':''} onclick="goP(${CP-1})">قبلی</button>`+nums.map(n=>n==='…'?'<span class="mut">…</span>':`<button class="s ${n==CP?'cur':''}" onclick="goP(${n})">${n}</button>`).join('')+`<button class="s" ${CP>=pages?'disabled':''} onclick="goP(${CP+1})">بعدی</button>`:'';
 return `<div class="pgr"><span class="mut sm">${(CP-1)*CPS+1}–${Math.min(total,CP*CPS)} از ${total} کلاینت</span><div class="pgb">${nav}</div>
 <label class="mut sm">تعداد در هر صفحه <select class="fsel" onchange="CPS=+this.value;CP=1;$('#clist').innerHTML=cliList()">${[10,20,50,100].map(n=>`<option ${n==CPS?'selected':''}>${n}</option>`).join('')}</select></label></div>`}

function cliList(){
 const f=cliFiltered(),pages=Math.max(1,Math.ceil(f.length/CPS));CP=Math.min(CP,pages);
 const tools=selecting?`<div class="acts bulkbar"><button class="s" onclick="pickPage()">انتخاب صفحه</button><button class="s" onclick="chosen.clear();redrawList()">پاک کردن</button><button class="p" onclick="bulkDialog([...chosen])">عملیات روی <span id="chosenCount">${fa(chosen.size)}</span> کاربر</button></div>`:'';
 return tools+(f.length?`<div class="clientgrid">${f.slice((CP-1)*CPS,CP*CPS).map(cliRow).join('')}</div>`+pager(f.length):'<div class="empty">کاربری برای نمایش وجود ندارد.</div>')
}
function setQ(v){CQ=v;CP=1;redrawList()}
function goP(n){CP=n;redrawList();$('#ctool').scrollIntoView({behavior:'smooth',block:'start'})}
function cliHTML(){
 const tabs=[['all','همه'],['online','آنلاین'],['soon','نزدیک انقضا'],['expired','منقضی'],['low','حجم کم'],['limit','اتمام حجم'],['active','فعال'],['disabled','غیرفعال']];
 return (isA()?meCard():'')+`<div class="filter13" id="ctool"><div class="find">${ico('search')}<input id="cq" type="search" dir="auto" placeholder="جستجوی نام، گروه یا اینباند" value="${esc(CQ)}" oninput="setQ(this.value)" autocomplete="off"></div>
 <button class="s" aria-pressed="${selecting}" onclick="selecting=!selecting;chosen.clear();render()">${selecting?'لغو انتخاب':'انتخاب گروهی'}</button>
 ${S.groups.length?`<select class="fsel" aria-label="فیلتر گروه" onchange="groupFilter=this.value;chosen.clear();CP=1;render()"><option value="all">همهٔ گروه‌ها</option><option value="0" ${groupFilter==='0'?'selected':''}>بدون گروه</option>${S.groups.map(g=>`<option value="${g.id}" ${String(g.id)===groupFilter?'selected':''}>${esc(g.name)}</option>`).join('')}</select>`:''}
 ${isA()||!S.admins.length?'':`<select class="fsel" aria-label="مدیر کاربر" onchange="CF=this.value;chosen.clear();CP=1;render()"><option value="all">همهٔ مدیران</option><option value="0" ${CF==='0'?'selected':''}>مدیر اصلی</option>${S.admins.map(a=>`<option value="${a.id}" ${CF==String(a.id)?'selected':''}>${esc(a.username)}</option>`).join('')}</select>`}</div>
 <div class="tabs13">${tabs.map(([f,l])=>`<button class="raw ${filterState===f?'picked':''}" onclick="filterState='${f}';CP=1;chosen.clear();render()">${l}</button>`).join('')}</div><div id="clist">${cliList()}</div>`
}
function backupBox(b){
 return `<div class="card"><div class="ch">${ico('timer')}بکاپ خودکار دیتابیس</div>
 <div class="mut">زمان سرور ${esc(b.server_time)} · آخرین بکاپ خودکار ${b.last?new Date(b.last*1000).toLocaleString('fa-IR'):'هنوز اجرا نشده'} ${b.running?'· در حال اجرا':''}</div>
 ${b.error?`<div class="b bad">خطای بکاپ · ${esc(b.error)}</div>`:''}
 <div class="g2"><div class="fg"><label>تناوب</label><select id="bmode">${[['off','خاموش'],['daily','روزانه'],['weekly','هر ۷ روز']].map(([k,n])=>`<option value="${k}" ${b.mode===k?'selected':''}>${n}</option>`).join('')}</select></div>
 <div class="fg"><label>ساعت شروع به وقت سرور</label><input type="time" id="bhour" value="${esc(b.hour)}"></div>
 <div class="fg"><label>تعداد نسخه‌های خودکار برای نگهداری (۱ تا ۳۰)</label><input type="number" min="1" max="30" id="bkeep" value="${b.keep}"></div></div>
 <p class="mut sm">فقط هنگام اجرای پنل، در <bdi dir="ltr">/root/sepipanel-backups/</bdi> ذخیره می‌شود. نسخه‌های خودکار قدیمی‌تر از تعداد انتخابی پس از بکاپ موفق حذف می‌شوند. بکاپ‌های دستی حفظ می‌شوند.</p>
 <button class="p" onclick="act(()=>api('/backup/schedule','PUT',{mode:$('#bmode').value,hour:$('#bhour').value,keep:$('#bkeep').value}),'زمان‌بندی ذخیره شد')">ذخیرهٔ زمان‌بندی</button></div>`
}


const CLI=[{k:'name',l:'نام کلاینت',rtl:1},{k:'count',l:'تعداد (ساخت گروهی؛ نام‌ها شماره‌دار می‌شوند)',t:'number',create:1},
 {k:'note',l:'یادداشت',rtl:1},{k:'limit_gb',l:'محدودیت حجم (گیگابایت)',t:'number',h:'۰ = نامحدود'},
 {k:'max_users',l:'تعداد کاربر همزمان',t:'number',h:'۰ = نامحدود. مثلاً ۱ یعنی فقط یک نفر (یک آی‌پی) هم‌زمان می‌تواند وصل باشد و نفر دوم بلاک می‌شود. روی VLESS (سرور و نودها)، وایرگارد/AmneziaWG و L2TP اعمال می‌شود؛ OpenVPN خودش برای هر حساب فقط یک نشست نگه می‌دارد. در MTProto فقط سقف اتصال TCP داخل اینباند اعمال می‌شود.'},
 {k:'reset_period',l:'ریست خودکار ترافیک',t:'select',opts:[['','هرگز'],['daily','روزانه'],['weekly','هفتگی'],['monthly','ماهانه (هر ۳۰ روز)']]}];
function linkBlock(ib,L){const v=L||{};const f=(k,l,ph)=>`<div class="fg"><label>${l}</label><input class="l_${k}" value="${esc(v[k]??'')}" placeholder="${ph||''}"></div>`;
 return `<div class="lk" data-ib="${ib.id}"><label class="chk"><input type="checkbox" class="lkc" ${L?'checked':''}> <b>${esc(ib.name)}</b> <span class="mut">${esc(ib.remark)}${(ib.proto==='mtproto'||ib.proto==='vless'||ib.proto==='ss'||ib.proto==='trojan')?'':' · '+esc(ib.address4)}</span>${ib.proto==='mtproto'?' <span class="tag">Telegram · MTProto</span>':''}${ib.proto==='l2tp'?' <span class="tag">L2TP</span>':''}${ib.proto==='ovpn'?' <span class="tag">OpenVPN</span>':''}${ib.proto==='vless'?' <span class="tag">VLESS</span>':''}${ib.proto==='ss'?' <span class="tag">Shadowsocks</span>':''}${ib.proto==='trojan'?' <span class="tag">Trojan</span>':''}${ib.node_id?` <span class="tag">${esc(nodName(ib.node_id))}</span>`:''}</label>
 <details ${isA()||ib.proto!=='wg'?'hidden':''}><summary>تنظیمات ویژه این کلاینت در این اینباند</summary><div class="g2">${f('ip4','IPv4 ثابت','خودکار')}${f('allowed_ips','AllowedIPs کلاینت','پیش‌فرض اینباند')}
 ${f('keepalive','Keepalive','پیش‌فرض اینباند (۰=خاموش)')}${f('dns','DNS','پیش‌فرض اینباند')}${f('mtu','MTU','پیش‌فرض اینباند')}${f('extra_allowed','AllowedIPs اضافه سمت سرور','مثلا 192.168.50.0/24')}</div></details></div>`}
function localDate(ms){
 const d=new Date(ms);
 return [d.getFullYear(),String(d.getMonth()+1).padStart(2,'0'),String(d.getDate()).padStart(2,'0')].join('-')
}
function expiryValue(value,old){
 if(!value)return 0;
 return old&&localDate(old*1000)===value?old:Math.floor(new Date(value+'T23:59:59').getTime()/1000)
}
function cliModal(title,c,preset=null){const vals=c?{...c,limit_gb:c.limit_bytes?+(c.limit_bytes/1024**3).toFixed(3):0}:{limit_gb:0,max_users:0,count:1};
 const fields=CLI.filter(f=>!f.create||!c);
 const m=modal(`<h2>${title}</h2>${fields.map(f=>fieldHTML(f,vals,!!c)).join('')}
 <div class="fg"><label>تاریخ انقضا</label><input type="date" id="f_exp" value="${c&&c.expiry?localDate(c.expiry*1000):''}">
 <div style="margin-top:4px"><button class="s" type="button" data-d="30">+۳۰ روز</button> <button class="s" type="button" data-d="90">+۹۰ روز</button> <button class="s" type="button" data-d="0">نامحدود</button></div></div>
 ${clientGroupField(c,preset)}
 ${c&&!c.group_id?`<div id="legacyLinks"> <h4>اینباندها</h4>${S.inbounds.some(acceptsClient)?S.inbounds.filter(acceptsClient).map(ib=>{const L=c&&c.links.find(l=>l.inbound_id==ib.id);return linkBlock(ib,L?{...L,keepalive:L.keepalive<0?'':L.keepalive,mtu:L.mtu||''}:(!c&&ib.enabled?{}:null))}).join(''):'<div class="mut">اول یک اینباند بسازید.</div>'}</div>`:''}
 <div class="mfoot"><button class="s" id="mc">انصراف</button><button class="p" id="ms">${ic('save')}ذخیره</button></div>`);
 const group=m.querySelector('#clientGroup');
 group.onchange=()=>{
  const selected=groupById(group.value);
  m.querySelector('#groupPreview').innerHTML=selected?groupChips(selected.inbound_ids):'';
  if(m.querySelector('#legacyLinks'))m.querySelector('#legacyLinks').hidden=!!group.value
 };
 group.onchange();
 m.querySelectorAll('[data-d]').forEach(b=>b.onclick=()=>{const d=+b.dataset.d;const e=m.querySelector('#f_exp');if(!d){e.value='';return}const base=c&&c.expiry*1000>Date.now()?c.expiry*1000:Date.now();e.value=localDate(base+d*864e5)});
 m.querySelector('#mc').onclick=()=>m.remove();
 {const ni=m.querySelector('#f_name');if(ni){const w=document.createElement('div');w.style.cssText='display:flex;gap:8px;align-items:center';ni.parentNode.insertBefore(w,ni);w.appendChild(ni);ni.style.flex='1';ni.style.minWidth='0';
  const rb=document.createElement('button');rb.type='button';rb.className='s';rb.style.whiteSpace='nowrap';rb.textContent='🎲 رندوم';rb.onclick=()=>{ni.value=rndName()};w.appendChild(rb)}}
 m.querySelector('#ms').onclick=async()=>{const o=collect(fields,!!c);const ev=m.querySelector('#f_exp').value;o.expiry=expiryValue(ev,c&&c.expiry);if(c&&Number(o.limit_gb)===vals.limit_gb)delete o.limit_gb;
  const gid=+group.value||null;
  if(!c&&!gid)return toast('گروه اشتراک را انتخاب کنید',1);
  if(!c||gid!==(c.group_id||null)){
   if(c&&gid&&!confirm('فقط اینباندهای گروه جدید باقی بمانند؟ اتصال‌های مشترک حفظ می‌شوند.'))return;
   o.group_id=gid
  }else if(!gid) o.links=[...m.querySelectorAll('.lk')].filter(b=>b.querySelector('.lkc').checked).map(b=>{const g=k=>b.querySelector('.l_'+k).value.trim();return{inbound_id:+b.dataset.ib,ip4:g('ip4'),allowed_ips:g('allowed_ips'),keepalive:g('keepalive'),dns:g('dns'),mtu:g('mtu'),extra_allowed:g('extra_allowed')}});
  const btn=m.querySelector('#ms');btn.disabled=true;
  try{if(await act(()=>api(c?'/clients/'+c.id:'/clients',c?'PUT':'POST',o),'ذخیره شد'))m.remove()}finally{btn.disabled=false}}}
function newCli(){
 if(!S.groups.some(g=>g.subscription_ids.length)){
  if(isA())return toast('از مدیر اصلی بخواهید یک گروه فعال بسازد',1);
  if(!S.inbounds.some(i=>i.enabled&&!i.exclude_sub&&acceptsClient(i))){navTo('inb');return toast('ابتدا یک اینباند فعال داخل ساب بسازید',1)}
  return groupEditor(0,true)
 }
 cliModal('کلاینت جدید',null)
}
function editCli(id){cliModal('ویرایش کلاینت',S.clients.find(x=>x.id==id))}
function delCli(id,n){if(confirm(`کلاینت ${n} حذف شود؟`))act(()=>api('/clients/'+id,'DELETE'),'حذف شد')}
function subModal(id){const c=S.clients.find(x=>x.id==id);const u=c.sub_url;
 const m=modal(`<h2>اشتراک ${esc(c.name)}</h2><div class="fg"><label>لینک ساب (Hiddify / v2rayN / NekoBox / sing-box)</label><input readonly value="${esc(u)}" onclick="this.select()"></div>
 ${c.custom_sub_url?`<div class="fg"><label>ساب کاستوم (کانفیگ کامل JSON — v2rayNG)</label><input readonly value="${esc(c.custom_sub_url)}" onclick="this.select()"><button class="s" style="margin-top:6px" onclick="copy('${esc(c.custom_sub_url)}')">کپی ساب سازگار با نسخه‌های قدیمی</button>
 <button class="s" style="margin-top:6px" onclick="copy('${esc(c.custom_sub_flat_url)}')">کپی ساب Xray جدید (Flat)</button>
 <small>برای هسته‌های جدید از Flat استفاده کنید. اعتبارسنجی گواهی در این خروجی فعال است.</small></div>`:''}
 ${S.server.qr?`<img class="qr" src="/sub/${c.token}/link.svg" alt="QR">`:'<div class="mut">برای QR دستور pip install qrcode را اجرا کنید.</div>'}
 <div class="acts"><button class="s" id="b1">کپی لینک</button><button class="s" onclick="window.open('${esc(u)}?format=html')">صفحه اشتراک</button>
 <button class="s" onclick="window.open('${esc(u)}?format=conf')">همه کانفیگ‌ها (.conf)</button><button class="s" onclick="window.open('${esc(u)}?format=raw')">لینک‌های خام</button></div>
 <h4>دانلود تک‌تک</h4><div class="acts">${c.links.filter(l=>l.proto==='wg'||l.proto==='ovpn').map(l=>`<a class="btn" href="/sub/${c.token}/${l.inbound_id}.${l.proto==='ovpn'?'ovpn':'conf'}">${esc(l.ib_name)}.${l.proto==='ovpn'?'ovpn':'conf'}</a>`).join('')||'<span class="mut">—</span>'}</div>
 ${c.links.filter(l=>l.proto==='vless'||l.proto==='ss'||l.proto==='trojan').map(l=>`<h4>${esc(l.ib_name)} — ${l.proto==='ss'?'Shadowsocks':l.proto==='trojan'?'Trojan':'VLESS'}</h4><div class="acts"><button class="btn" onclick="copy(this.dataset.v)" data-v="${esc(l.vlink||'')}">کپی لینک ${l.proto==='ss'?'ss://':l.proto==='trojan'?'trojan://':'vless://'}</button></div>`).join('')}
 ${c.links.filter(l=>l.proto==='mtproto'&&l.mt).map(l=>`<h4>${esc(l.ib_name)} · Telegram</h4>${mtButtons(l.mt,S.server.qr&&!S.inbounds.find(i=>i.id===l.inbound_id)?.exclude_sub?'/sub/'+c.token+'/'+l.inbound_id+'.svg':'')}
 <button class="s d" style="margin-top:8px" onclick="mtRotate(this,${id},${l.inbound_id})">تغییر کلید همین پروکسی</button>`).join('')}
 ${c.links.filter(l=>l.proto==='l2tp').map(l=>{const ib=S.inbounds.find(x=>x.id==l.inbound_id)||{};const cv=(k,v)=>`<span style="cursor:pointer" onclick="copy('${esc(v)}')">${k}: <b>${esc(v)}</b></span>`;
  return `<h4>${esc(l.ib_name)} — L2TP/IPsec</h4><div class="meta">${cv('Server',ib.endpoint||location.hostname)}${cv('Username',l.l2tp_user)}${cv('Password',l.l2tp_pass)}${cv('IPsec PSK',ib.psk||'')}</div>`}).join('')}
 <h4>امنیت</h4><div class="acts"><button class="s d" id="b2">ساخت لینک ساب جدید</button><button class="s d" id="b3">ساخت دوباره کلیدهای کلاینت</button></div>
 <div class="mfoot"><button class="s" id="x">بستن</button></div>`);
 m.querySelector('#b1').onclick=()=>copy(u);m.querySelector('#x').onclick=()=>m.remove();
 m.querySelector('#b2').onclick=async()=>{if(confirm('لینک قبلی از کار می‌افتد. ادامه؟')&&await act(()=>api('/clients/'+id+'/reset-token','POST'),'لینک جدید ساخته شد'))m.remove()};
 m.querySelector('#b3').onclick=async()=>{if(confirm('کلیدهای کلاینت عوض می‌شود و کانفیگ‌های قبلی کار نمی‌کنند. ادامه؟')&&await act(()=>api('/clients/'+id+'/regen-keys','POST'),'کلیدها عوض شد'))m.remove()}}
/* ---------- وضعیت ---------- */
let SY=null,SYV='srv',SHOWIP=false,STI=null;
const dur=s=>{s=Math.floor(s||0);const d=Math.floor(s/86400),h=Math.floor(s%86400/3600),m=Math.floor(s%3600/60);return d?`${d} روز و ${h} ساعت`:h?`${h} ساعت و ${m} دقیقه`:`${m} دقیقه`};
let staBusy=false;
async function staPoll(){
 if(staBusy||document.hidden)return;
 staBusy=true;
 try{SY=await api('/sys');staPaint()}
 catch(e){const el=$('#sta');if(el)el.innerHTML='<div class="empty">دریافت وضعیت ناموفق بود. تلاش مجدد تا چند ثانیه دیگر…</div>'}
 finally{staBusy=false}}
function copyHealth(){
 if(!SY||!SY.health)return;
 const {health,panel,panel_up,disk}=SY;
 copy(JSON.stringify({...health,rss_bytes:panel.rss,threads:panel.threads,uptime_s:Math.floor(panel_up),disk_free_bytes:disk.free},null,2))}
function healthHTML(w){
 if(!w)return '';
 const cell=(k,v)=>`<div><small>${k}</small><b>${v}</b></div>`;
 return `<div class="card"><div class="row"><div class="ch" style="margin:0">${ic('pulse')}سلامت پنل و ساب</div>
 <button class="s" onclick="copyHealth()">کپی گزارش بدون اطلاعات کاربران</button></div>
 <p class="mut sm">آمار از زمان اجرای پنل · HTTPS داخلی ${w.tls?'فعال':'غیرفعال'}</p>
 <div class="kv">
 ${cell('اتصال‌های فعال وب',w.active+' / '+w.limit)}${cell('اوج اتصال هم‌زمان',w.peak)}
 ${cell('رد به دلیل تکمیل ظرفیت',w.rejected)}${cell('فایل‌های باز',w.open_files??'—')}
 ${w.tls?cell('اتمام مهلت TLS',w.tls_timeouts)+cell('خطای اتصال TLS',w.tls_errors):''}
 ${cell('پاسخ موفق ساب',w.sub_ok)}${cell('خطای سرور ساب (5xx)',w.sub_errors)}
 ${cell('نود در حال بررسی',w.node_checks)}${cell('بررسی تکراری ردشده',w.node_skips)}
 </div></div>`}
function staStart(){staStop();if(SY)staPaint();staPoll();STI=setInterval(staPoll,5000)}
function staStop(){if(STI){clearInterval(STI);STI=null}}
function staHTML(){return '<div id="sta"><div class="empty">در حال بارگذاری…</div></div>'}
function lchart(k,ser,fmt,fix){const W=600,H=150,n=Math.max(2,...ser.map(s=>s.d.length)),mx=fix||Math.max(1,...ser.flatMap(s=>s.d))*1.12;
 const X=(i,len)=>((n-len+i)*W/(n-1)).toFixed(1),Y=v=>(H-3-(Math.min(v,mx)/mx)*(H-8)).toFixed(1);
 const defs=ser.map((s,i)=>`<linearGradient id="${k}${i}" x1="0" y1="0" x2="0" y2="1"><stop offset="0" stop-color="${s.c}" stop-opacity=".32"/><stop offset="1" stop-color="${s.c}" stop-opacity="0"/></linearGradient>`).join('');
 const grid=[.25,.5,.75].map(f=>`<line x1="0" x2="${W}" y1="${(H*f).toFixed(1)}" y2="${(H*f).toFixed(1)}" stroke="#223356" stroke-dasharray="3 5" vector-effect="non-scaling-stroke"/>`).join('');
 const body=ser.map((s,i)=>{if(s.d.length<2)return '';const pts=s.d.map((v,j)=>X(j,s.d.length)+','+Y(v)).join(' L');
  return `<path d="M${pts} L${W},${H} L${X(0,s.d.length)},${H}Z" fill="url(#${k}${i})"/><path d="M${pts}" fill="none" stroke="${s.c}" stroke-width="2" stroke-linejoin="round" vector-effect="non-scaling-stroke"/>`}).join('');
 return `<div class="ch2" dir="ltr"><span class="mx">${fmt(mx)}</span><svg viewBox="0 0 ${W} ${H}" preserveAspectRatio="none"><defs>${defs}</defs>${grid}${body}</svg></div>`}
function gauge(label,pct,main,sub){const r=38,C=2*Math.PI*r,col=pct>=90?'var(--bad)':pct>=70?'var(--warn)':'var(--ok)';
 return `<div class="gc"><svg viewBox="0 0 100 100" class="gr"><circle cx="50" cy="50" r="${r}" fill="none" stroke="#1b2a47" stroke-width="9"/><circle cx="50" cy="50" r="${r}" fill="none" stroke="${col}" stroke-width="9" stroke-linecap="round" stroke-dasharray="${(C*pct/100).toFixed(1)} ${C.toFixed(1)}" transform="rotate(-90 50 50)"/><text x="50" y="56" text-anchor="middle" class="gt">${Math.round(pct)}%</text></svg>
 <div><span class="gl">${label}</span><b>${main}</b><small>${sub}</small></div></div>`}
function staPaint(){const e=$('#sta'),y=SY;if(!e||!y)return;
 const h=y.hist||[],ls=h[h.length-1]||{cpu:0,ram:0,rx:0,tx:0,wrx:0,wtx:0,tcp:0,udp:0},col=k=>h.map(x=>x[k]);
 const m=y.mem,mu=m.total-m.avail,sw=m.swap_total-m.swap_free,pc=(a,b)=>b?Math.min(100,a*100/b):0;
 const span=h.length>1?Math.max(1,Math.round((h[h.length-1].t-h[0].t)/60)):0,wg=SYV==='wg';
 const U=wg?'wrx':'tx',D=wg?'wtx':'rx',lu=wg?'آپلود کاربران':'ارسال',ld=wg?'دانلود کاربران':'دریافت';
 const tot=wg?[y.net.wrx,y.net.wtx]:[y.net.tx,y.net.rx],pk=Math.max(0,...h.map(x=>x[U]+x[D]));
 const sp=v=>fmtB(v)+'/s',tt=ls.tcp+ls.udp;
 e.innerHTML=`<div class="sg4">
 ${gauge('پردازنده',ls.cpu,'Load '+y.load.map(v=>v.toFixed(2)).join(' · '),`${y.cores} هسته${y.mhz?' · '+(y.mhz/1000).toFixed(2)+' GHz':''}`)}
 ${gauge('حافظه (RAM)',pc(mu,m.total),fmtB(mu),'از '+fmtB(m.total))}
 ${gauge('Swap',pc(sw,m.swap_total),m.swap_total?fmtB(sw):'—',m.swap_total?'از '+fmtB(m.swap_total):'فعال نیست')}
 ${gauge('دیسک',pc(y.disk.used,y.disk.total),fmtB(y.disk.used),`آزاد ${fmtB(y.disk.free)} از ${fmtB(y.disk.total)}`)}</div>
 ${healthHTML(y.health)}
 <div class="card"><div class="row"><div class="ch" style="margin:0">${ic('pulse')}ترافیک و سرعت شبکه</div>
  <div class="seg"><button class="${wg?'':'on'}" onclick="SYV='srv';staPaint()">کل سرور</button><button class="${wg?'on':''}" onclick="SYV='wg';staPaint()">وایرگارد</button></div></div>
  <div class="pills"><span class="pl a">↓ ${ld}: ${sp(ls[D])}</span><span class="pl b2">↑ ${lu}: ${sp(ls[U])}</span></div>
  ${lchart('tr',[{d:col(D),c:'#38bdf8'},{d:col(U),c:'#a78bfa'}],sp)}
  <div class="trio"><div><small>${lu} (مجموع)</small><b>${fmtB(tot[0])}</b></div><div><small>${ld} (مجموع)</small><b>${fmtB(tot[1])}</b></div><div><small>اوج در ${span} دقیقه اخیر</small><b>${sp(pk)}</b></div></div></div>
 <div class="sg2" style="margin-top:14px"><div class="card"><div class="ch">${ic('server')}تاریخچه CPU و RAM <span class="mut sm">(${span} دقیقه اخیر)</span></div>
  <div class="pills"><span class="pl" style="background:rgba(245,158,11,.14);color:#fbbf24">CPU ${ls.cpu.toFixed(1)}%</span><span class="pl" style="background:rgba(34,197,94,.14);color:#4ade80">RAM ${ls.ram.toFixed(1)}%</span></div>
  ${lchart('hs',[{d:col('cpu'),c:'#f59e0b'},{d:col('ram'),c:'#22c55e'}],v=>Math.round(v)+'%',100)}</div>
 <div class="card"><div class="ch">${ic('globe')}اتصال‌های باز</div><div style="font-size:26px;font-weight:700;line-height:1.3">${tt} <small class="mut" style="font-size:13px;font-weight:400">سوکت</small></div>
  <div class="split"><i style="width:${tt?ls.tcp*100/tt:0}%;background:#60a5fa"></i><i style="width:${tt?ls.udp*100/tt:0}%;background:#f472b6"></i></div>
  <div class="pills" style="margin-top:0"><span class="pl" style="background:rgba(96,165,250,.14);color:#93c5fd">TCP ${ls.tcp}</span><span class="pl" style="background:rgba(244,114,182,.14);color:#f9a8d4">UDP ${ls.udp}</span></div>
  ${lchart('sk',[{d:h.map(x=>x.tcp+x.udp),c:'#60a5fa'}],v=>Math.round(v))}</div></div>
 <div class="sg2"><div class="card"><div class="ch">${ic('shield')}وایرگارد</div><div class="kv">
  <div><small>اینباند فعال</small><b>${y.wg.up} / ${y.wg.total}</b></div><div><small>کلاینت‌ها</small><b>${y.wg.clients}</b></div>
  <div><small>آنلاین</small><b>${y.wg.online}</b></div><div><small>مصرف کل کلاینت‌ها</small><b>${fmtB(y.wg.usage)}</b></div></div></div>
 <div class="card"><div class="ch">${ic('info')}سرور و پنل</div><div class="kv">
  <div><small>روشن بودن سرور</small><b style="direction:rtl">${dur(y.uptime)}</b></div><div><small>اجرای پنل</small><b style="direction:rtl">${dur(y.panel_up)}</b></div>
  <div><small>RAM پنل</small><b>${fmtB(y.panel.rss)}</b></div><div><small>Thread پنل</small><b>${y.panel.threads}</b></div>
  <div><small>هاست</small><b>${esc(y.host)}</b></div><div><small>کرنل</small><b>${esc(y.kernel)}</b></div></div>
  ${y.model?`<div class="mut sm" style="direction:ltr;text-align:left;margin-top:8px">${esc(y.model)}</div>`:''}</div></div>
 <div class="card"><div class="row"><div class="ch" style="margin:0">${ic('globe')}آدرس‌های سرور</div><button class="s" onclick="SHOWIP=!SHOWIP;staPaint()">${SHOWIP?'مخفی کردن':'نمایش'}</button></div>
  <div class="ipl ${SHOWIP?'':'hid'}" style="margin-top:12px">${y.ips.map(a=>`<span>${esc(a.ip)} <small class="mut">${esc(a.i)}</small></span>`).join('')||'<span class="mut">—</span>'}</div></div>`}
/* ---------- ادمین‌ها ---------- */
function admHTML(){return `<div class="bar2"><span></span><button class="p" onclick="admModal(null)">+ ادمین جدید</button></div>`+
 (S.admins.map(a=>{const pct=a.limit_bytes?Math.min(100,a.used_bytes*100/a.limit_bytes):0,st=STL[a.state]||[a.state,''];
 return `<article class="card ${a.state=='active'?'up':''}"><div class="row"><h3><span class="dot ${a.online?'on':''}"></span>${esc(a.username)}<small>${esc(a.name)} ${esc(a.note)}</small></h3><span class="b ${st[1]}">${st[0]}</span></div>
 <div class="pg"><i style="width:${pct}%"></i></div>
 <div class="meta"><span>مصرف: <b>${fmtB(a.used_bytes)}</b> / <b>${a.limit_bytes?fmtB(a.limit_bytes):'نامحدود'}</b></span><span>باقی‌مانده: <b>${a.limit_bytes?fmtB(Math.max(0,a.limit_bytes-a.used_bytes)):'نامحدود'}</b></span>
 <span>انقضا: <b style="direction:rtl">${fmtD(a.expiry)}${dleft(a.expiry)}</b></span><span>کلاینت‌ها: <b>${a.clients}</b> (آنلاین ${a.online})</span><span>آخرین ورود: <b style="direction:rtl">${ago(a.last_login)}</b></span></div>
 <div class="acts"><button class="s" onclick="renewAdm(${a.id})">تمدید / افزودن</button><button class="s" onclick="admModal(${a.id})">ویرایش</button>
 <button class="s" onclick="if(confirm('مصرف حجم این ادمین صفر شود؟'))act(()=>api('/admins/${a.id}/reset-traffic','POST'),'حجم ریست شد')">ریست حجم</button>
 <button class="s" onclick="CF='${a.id}';TAB='cli';filterState='all';CQ='';CP=1;chosen.clear();render()">کلاینت‌ها</button>
 <button class="s" onclick="act(()=>api('/admins/${a.id}/toggle','POST'))">${a.enabled?'غیرفعال‌سازی':'فعال‌سازی'}</button>
 <button class="s d" onclick="delAdm(${a.id},'${esc(a.username)}')">حذف</button></div></article>`}).join('')||'<div class="empty">هنوز ادمینی نساخته‌اید.</div>')}
function admModal(id){const a=id?S.admins.find(x=>x.id==id):null;const v=a||{username:'',name:'',note:'',limit_bytes:0,expiry:0};const gb=v.limit_bytes?+(v.limit_bytes/1024**3).toFixed(3):0;
 const m=modal(`<h2>${a?'ویرایش ادمین':'ادمین جدید'}</h2>
 <div class="fg"><label>نام کاربری ورود</label><input id="ad_u" value="${esc(v.username)}" autocomplete="off"></div>
 <div class="fg"><label>رمز عبور${a?' (خالی = بدون تغییر)':''}</label><input id="ad_p" autocomplete="new-password" placeholder="حداقل ۸ کاراکتر"><div style="margin-top:4px"><button class="s" type="button" id="ad_r">ساخت رمز تصادفی</button></div></div>
 <div class="fg"><label>نام نمایشی</label><input id="ad_n" value="${esc(v.name)}" style="direction:rtl;text-align:right"></div>
 <div class="fg"><label>یادداشت</label><input id="ad_t" value="${esc(v.note)}" style="direction:rtl;text-align:right"></div>
 <div class="fg"><label>سقف حجم کل (گیگابایت)</label><input id="ad_g" type="number" step="any" value="${gb}"><small>۰ = نامحدود. ترافیک مصرفی همهٔ کلاینت‌های این ادمین از این سقف کم می‌شود؛ با تمام‌شدن آن، کلاینت‌هایش قطع می‌شوند.</small></div>
 <div class="fg"><label>تاریخ انقضا</label><input type="date" id="ad_e" value="${v.expiry?localDate(v.expiry*1000):''}"><small>خالی = نامحدود. بعد از انقضا کلاینت‌های ادمین قطع می‌شوند.</small>
 <div style="margin-top:4px"><button class="s" type="button" data-d="30">+۳۰ روز</button> <button class="s" type="button" data-d="90">+۹۰ روز</button> <button class="s" type="button" data-d="0">نامحدود</button></div></div>
 <div class="mfoot"><button class="s" id="mc">انصراف</button><button class="p" id="ms">${ic('save')}ذخیره</button></div>`);
 m.querySelector('#ad_r').onclick=()=>{m.querySelector('#ad_p').value=[...crypto.getRandomValues(new Uint8Array(12))].map(b=>'abcdefghjkmnpqrstuvwxyzABCDEFGHJKLMNPQRSTUVWXYZ23456789'[b%55]).join('')};
 m.querySelectorAll('[data-d]').forEach(b=>b.onclick=()=>{const d=+b.dataset.d,e=m.querySelector('#ad_e');if(!d){e.value='';return}const base=a&&a.expiry*1000>Date.now()?a.expiry*1000:Date.now();e.value=localDate(base+d*864e5)});
 m.querySelector('#mc').onclick=()=>m.remove();
 m.querySelector('#ms').onclick=async()=>{const ev=m.querySelector('#ad_e').value;const o={username:m.querySelector('#ad_u').value.trim(),password:m.querySelector('#ad_p').value,name:m.querySelector('#ad_n').value,note:m.querySelector('#ad_t').value,limit_gb:m.querySelector('#ad_g').value,expiry:expiryValue(ev,a&&a.expiry)};
  if(a&&Number(o.limit_gb)===gb)delete o.limit_gb;
  if(await act(()=>api(a?'/admins/'+a.id:'/admins',a?'PUT':'POST',o),'ذخیره شد'))m.remove()}}
function renewAdm(id){const a=S.admins.find(x=>x.id==id);
 formModal('تمدید / افزودن — '+esc(a.username),[{s:`وضعیت فعلی: مصرف ${fmtB(a.used_bytes)} از ${a.limit_bytes?fmtB(a.limit_bytes):'نامحدود'} · انقضا ${fmtD(a.expiry)}`},
  {k:'add_gb',l:'افزودن حجم (گیگابایت)',t:'number',h:'به سقف حجم فعلی اضافه می‌شود'},
  {k:'add_days',l:'افزودن زمان (روز)',t:'number',h:'به تاریخ انقضای فعلی اضافه می‌شود؛ اگر منقضی شده یا نامحدود بوده، از امروز شمرده می‌شود'},
  {k:'reset_usage',l:'ریست حجم مصرفی (مصرف از صفر شروع شود)',t:'check'},
  {k:'reset_time',l:'ریست زمان (به‌جای افزودن، روزهای بالا از همین الان شمرده شود)',t:'check'}],{add_gb:0,add_days:0},false,
  o=>act(()=>api('/admins/'+id+'/renew','POST',o),'انجام شد'))}
function delAdm(id,n){if(!confirm(`ادمین ${n} حذف شود؟`))return;const dc=confirm('کلاینت‌های این ادمین هم حذف شوند؟\nتأیید = حذف کلاینت‌ها   |   انصراف = انتقال به مدیر اصلی');act(()=>api('/admins/'+id,'DELETE',{delete_clients:dc}),'حذف شد')}
/* ---------- تنظیمات ---------- */
function monitorBox(){
 const m=S.monitor||{},age=S.server.now-m.last_watch;
 return `<div class="card" id="monitor15"><div class="ch">${ic('shield')}پایش و بازیابی</div>
 <div class="acts"><span class="pill" style="--col:var(--${m.last_watch&&age<100?'ok':'warn'})">${m.last_watch&&age<100?'پایشگر پاسخ می‌دهد':'پایشگر هنوز تأیید نشده'}</span>
 <button class="s" onclick="monitorLog()">گزارش رویدادها (${fa(m.count||0)})</button>
 <button class="s" onclick="monitorSettings()">تنظیمات پایش</button></div>
 <p class="mut">بازیابی خودکار ${m.automatic?'روشن':'خاموش'} · هشدار تلگرام ${m.telegram?'روشن':'خاموش'}</p>
 ${m.alert_error?'<p role="alert">ارسال آخرین هشدار تلگرام ناموفق بود.</p>':''}</div>`
}
async function monitorLog(){
 const box=modal(`<h2>گزارش رویدادها</h2><div id="report15" class="mut">در حال دریافت…</div>
 <div class="mfoot"><button class="s">بستن</button><button class="p">تازه‌سازی</button></div>`);
 box.querySelector('.s').onclick=()=>box.remove();
 const refresh=async()=>{
  const el=box.querySelector('#report15');
  try{
   const r=await api('/monitor');
   el.innerHTML=r.events.map(e=>`<div style="padding:10px 0;border-bottom:1px solid var(--line)"><small>${esc(new Date(e.ts*1000).toLocaleString('fa-IR'))}</small>
   <div style="color:var(--${e.severity==='error'?'bad':e.severity==='warn'?'warn':'ok'})">${esc(e.message)}</div></div>`).join('')||'رویدادی ثبت نشده است.'
  }catch(e){el.textContent=e.message}
 };
 box.querySelector('.p').onclick=refresh;await refresh()
}
function monitorSettings(){
 const m=S.monitor||{};
 const box=modal(`<h2>تنظیمات پایش</h2>
 <div class="fg"><label class="chk"><input id="repair15" type="checkbox" ${m.automatic?'checked':''}>بازیابی خودکار پنل و اینباندهای فعال</label>
 <small>پس از چند بررسی ناموفق، حداکثر ۳ بار در ساعت برای هر سرویس. توقف دستی پنل از طریق systemctl حفظ می‌شود.</small></div>
 <div class="fg"><label class="chk"><input id="notify15" type="checkbox" ${m.telegram?'checked':''}>ارسال هشدار تلگرام</label></div>
 <div id="bot15"><p class="mut">ابتدا ربات را در تلگرام شروع کنید. فقط وضعیت سرویس و شمارهٔ آن ارسال می‌شود. ${m.telegram?'برای حفظ مقصد فعلی هر دو کادر را خالی بگذارید. خاموش کردن هشدار، اطلاعات ربات را حذف می‌کند.':''}</p>
 <div class="fg"><label>توکن ربات</label><input dir="ltr" id="botToken15" type="password" autocomplete="new-password"></div>
 <div class="fg"><label>شناسهٔ عددی گفت‌وگو</label><input dir="ltr" id="chat15" autocomplete="off"></div>
 ${m.telegram?'<button class="s" id="send15">ارسال تست به مقصد ذخیره‌شده</button>':''}</div>
 <div class="mfoot"><button class="s" id="close15">انصراف</button><button class="p" id="save15">ذخیره</button></div>`);
 const e=id=>box.querySelector('#'+id+'15');
 e('notify').onchange=()=>e('bot').hidden=!e('notify').checked;e('notify').onchange();
 e('close').onclick=()=>box.remove();
 if(e('send'))e('send').onclick=()=>act(()=>api('/monitor/test','POST',{}),'پیام آزمایشی ارسال شد');
 e('save').onclick=async()=>{
  const telegram=e('notify').checked, automatic=e('repair').checked;
  const token=telegram?e('botToken').value.trim():'',chat=telegram?e('chat').value.trim():'';
  if((token||chat)&&!window.isSecureContext)return toast('برای ارسال توکن از HTTPS یا دسترسی محلی استفاده کنید',1);
  e('save').disabled=true;
  try{await api('/monitor','PUT',{automatic,telegram,token,chat});box.remove();toast('تنظیمات پایش ذخیره شد');await load()}
  catch(err){toast(err.message,1)}finally{e('save').disabled=false}
 }
}
async function checkInbound15(id,btn){
 btn.disabled=true;
 try{
  const r=await api('/inbounds/'+id+'/check','POST',{});
  const m=modal(`<h2>نتیجهٔ بررسی اینباند</h2><div class="kv">${r.checks.map(c=>`<span>${esc(c.label)}</span><b style="color:var(--${c.ok===true?'ok':c.ok===false?'bad':'warn'})">${c.ok===true?'تأیید شد':c.ok===false?'ناموفق':'نامشخص'}</b>`).join('')}</div>
   <p class="mut">این بررسی روی سرور انجام می‌شود. دسترسی از اینترنت و اتصال نهایی کاربر به شبکه بررسی نشده است.</p>
   <div class="mfoot"><button class="s">بستن</button></div>`);
  m.querySelector('button').onclick=()=>m.remove()
 }catch(e){toast(e.message,1)}finally{btn.disabled=false}
}

function setHTML(){const s=S.settings,p=S.panel,sv=S.server;setTimeout(remarkPrev,0);return `${monitorBox()}${backupBox(p.backup)}
${p.default_pass?`<div class="card" style="border-inline-start:4px solid var(--bad)"><b>هشدار امنیتی:</b> رمز پیش‌فرض داخل فایل هنوز فعال است. همین حالا از «حساب مدیر» عوضش کن.</div>`:''}
${p.restart_needed?`<div class="card" style="border-inline-start:4px solid var(--warn)">تغییر پورت/HTTPS ذخیره شده ولی هنوز اعمال نشده. <button class="p" onclick="restartPanel()">ری‌استارت پنل</button></div>`:''}
<div class="sgrid"><div class="card"><div class="ch">${ic('globe')}دامنه، پورت و HTTPS پنل</div>
 <div class="fg"><label>دامنه پنل</label><input id="p_dom" value="${esc(p.domain)}" placeholder="panel.example.com"><small>رکورد A دامنه باید به IP همین سرور اشاره کند. لینک‌های ساب با این دامنه ساخته می‌شوند.</small></div>
 <div class="g2"><div class="fg"><label>پورت پنل</label><input id="p_port" type="number" value="${p.port}"></div>
 <div class="fg"><label>مسیر مخفی (اختیاری)</label><input id="p_path" value="${esc(p.path)}" placeholder="مثلا x7k2q9"></div></div>
 <div class="fg"><label>مسیر فایل گواهی (fullchain.pem)</label><input id="p_cert" value="${esc(p.cert)}" placeholder="/etc/letsencrypt/live/panel.example.com/fullchain.pem"></div>
 <div class="fg"><label>مسیر کلید خصوصی (privkey.pem)</label><input id="p_key" value="${esc(p.key)}"></div>
 <div class="fg"><label>فقط این IPها به پنل دسترسی داشته باشند (اختیاری)</label><input id="p_allow" value="${esc(p.allowed_ips)}" placeholder="1.2.3.4, 10.0.0.0/8"><small>لینک‌های ساب مشمول این محدودیت نیستند. پشت پروکسی معکوس از این گزینه استفاده نکن. اگر قفل شدی: python3 sepipanel.py --reset</small></div>
 <div class="acts"><button class="p" onclick="savePanel()">${ic('save')}ذخیره تغییرات</button><button class="s" onclick="restartPanel()">ری‌استارت پنل</button></div>
 <h4>گواهی رایگان Let's Encrypt</h4>
 <div class="fg"><label>ایمیل</label><input id="p_mail" placeholder="you@example.com"></div>
 <button class="s" onclick="issueCert()" ${p.certbot?'':'disabled'}>دریافت گواهی با certbot</button>
 <div><small class="mut">${p.certbot?'پورت 80 باید آزاد باشد. بعد از دریافت، پنل را ری‌استارت کن.':'certbot نصب نیست: apt install certbot'}</small></div></div>
<div class="card"><div class="ch">${ic('shield')}حساب مدیر</div>
 <div class="fg"><label>رمز فعلی</label><input id="a_cur" type="password" autocomplete="current-password"></div>
 <div class="fg"><label>نام کاربری</label><input id="a_user" value="${esc(p.user)}"></div>
 <div class="fg"><label>رمز جدید (حداقل ۱۰ کاراکتر؛ خالی = بدون تغییر)</label><input id="a_new" type="password" autocomplete="new-password"></div>
 <button class="p" onclick="saveAcct()">${ic('save')}ذخیره تغییرات</button> <small class="mut">بعد از تغییر، نشست‌های دیگر بسته می‌شوند.</small></div>
<div class="card"><div class="ch">${ic('link')}تنظیمات اشتراک</div>
 <div class="fg"><label>آدرس عمومی پنل برای لینک ساب (اختیاری)</label><input id="s_u" value="${esc(s.public_url)}" placeholder="https://panel.example.com"><small>خالی = از دامنه‌ی بالا یا آدرس فعلی ساخته می‌شود. پشت nginx/کلودفلر پر کن.</small></div>
 <div class="fg"><label>عنوان اشتراک</label><input id="s_t" value="${esc(s.sub_title)}"></div>
 <div class="fg"><label>کانال تلگرام (نمایش در صفحهٔ ساب؛ اختیاری)</label><input id="s_tg" dir="ltr" value="${esc(s.sub_telegram||'')}" placeholder="sepiamDigee"></div>
 <div class="fg"><label>بازه آپدیت خودکار در اپ کلاینت (ساعت)</label><input id="s_i" type="number" value="${s.update_interval}"><small>نام داینامیک فقط وقتی تازه می‌شود که اپ کلاینت اشتراک را آپدیت کند؛ برای اعداد دقیق‌تر این را کم کن (مثلاً ۱ تا ۳).</small></div>
 <div class="fg"><label>قالب نام کانفیگ‌ها (نام داینامیک)</label><input id="s_r" dir="auto" value="${esc(s.sub_remark)}" oninput="remarkPrev()"><small>متغیرها: <code>{status}</code> (🟢 عادی / 🟡 رو به اتمام / 🔴 غیرفعال) · <code>{state}</code> · <code>{name}</code> · <code>{inbound}</code> · <code>{remark}</code> · <code>{left}</code> (حجم باقی‌مانده) · <code>{used}</code> · <code>{limit}</code> · <code>{days}</code> (روز باقی‌مانده). خالی = نام ساده.</small><div class="mut sm" id="s_rp" style="margin-top:4px"></div></div>
 <button class="p" onclick="saveSet()">${ic('save')}ذخیره تغییرات</button></div>
<div class="card"><div class="ch">${ic('info')}اطلاعات سرور</div><div class="meta"><span>WireGuard: <b>${esc(sv.wg||'نصب نیست')}</b></span><span>AmneziaWG: <b>${esc(sv.awg||'نصب نیست')}</b></span><span>اینترفیس خروجی: <b>${esc(sv.nat_iface)}</b></span><span>QR: <b>${sv.qr?'فعال':'نصب نیست'}</b></span><span>HTTPS: <b>${p.tls_on?'فعال':'خاموش'}</b></span></div></div></div>`}
function remarkPrev(){const e=$('#s_r'),o=$('#s_rp');if(!e||!o)return;const v={status:'🟢',state:'فعال',name:'ali',inbound:'آلمان',remark:'آلمان',left:'12.3 GB',used:'7.7 GB',limit:'20 GB',days:'20 روز'};o.textContent=e.value?'پیش‌نمایش: '+e.value.replace(/\{(\w+)\}/g,(m,k)=>v[k]??m):'پیش‌نمایش: ali-نام‌اینباند'}
function saveSet(){act(()=>api('/settings','PUT',{public_url:$('#s_u').value,sub_title:$('#s_t').value,sub_telegram:$('#s_tg').value,update_interval:$('#s_i').value,sub_remark:$('#s_r').value}),'ذخیره شد')}
function savePanel(){act(()=>api('/panel','PUT',{domain:$('#p_dom').value,port:$('#p_port').value,path:$('#p_path').value,cert:$('#p_cert').value,key:$('#p_key').value,allowed_ips:$('#p_allow').value}),'ذخیره شد')}
async function restartPanel(){if(!confirm('پنل ری‌استارت می‌شود و به آدرس جدید می‌روید. ادامه؟'))return;try{const r=await api('/panel/restart','POST');toast('در حال ری‌استارت…');setTimeout(()=>{location.href=r.url},3500)}catch(e){toast(e.message,1)}}
function issueCert(){toast('در حال گرفتن گواهی… (تا ۲ دقیقه)');act(()=>api('/panel/cert','POST',{domain:$('#p_dom').value,email:$('#p_mail').value}),'گواهی ساخته شد؛ پنل را ری‌استارت کنید')}
async function saveAcct(){try{await api('/panel/account','POST',{current:$('#a_cur').value,user:$('#a_user').value,password:$('#a_new').value});toast('ذخیره شد');$('#a_cur').value='';$('#a_new').value='';await load()}catch(e){toast(e.message,1)}}
setInterval(()=>{if(S&&S.probe_pending&&TAB==='inb'&&!document.hidden&&!$('.ov')&&!selecting)load(true)},3000);
load();setInterval(()=>{if(S&&!document.hidden&&!['set','move','warp','arvan'].includes(TAB)&&!document.querySelector('.ov')&&TAB!=='tun'&&TAB!=='sta'&&document.activeElement!==$('#cq')&&!selecting)load(true)},20000);
</script></body></html>"""


# ------------------------------ CLI (برای دستور sepipanel در ترمینال) ------------------------------
def cli_url(host=""):
    c = panel_cfg(); tls = bool(tls_files())
    h = c["domain"] or host or "SERVER_IP"
    if ":" in h and not h.startswith("["):
        h = f"[{h}]"
    u = f"{'https' if tls else 'http'}://{h}"
    if (tls and c["port"] != 443) or (not tls and c["port"] != 80):
        u += f":{c['port']}"
    return u + "/" + (c["path"] + "/" if c["path"] else "")


def cli(args):
    cmd = args[0] if args else "info"
    a = args[1:]
    c = panel_cfg()
    try:
        if cmd == "info":
            tls = tls_files()
            print(f"URL            : {cli_url(os.environ.get('WG_IP', ''))}")
            print(f"Username       : {admin_user()}")
            print(f"Password       : {'(changed - not shown)' if setting('admin_hash') else ADMIN_PASS + '  (default from file)'}")
            print(f"Port           : {c['port']}")
            print(f"Domain         : {c['domain'] or '-'}")
            print(f"Secret path    : /{c['path']}" if c["path"] else "Secret path    : -")
            print(f"HTTPS          : {'ON  (' + tls[0] + ')' if tls else 'OFF'}")
            print(f"Allowed IPs    : {c['allowed_ips'] or 'any'}")
            print(f"Inbounds       : {q('SELECT COUNT(*) n FROM inbounds', (), True)['n']}")
            print(f"Clients        : {q('SELECT COUNT(*) n FROM clients', (), True)['n']}")
        elif cmd == "get":
            k = a[0] if a else ""
            tls = bool(tls_files())
            vals = dict(port=c["port"], domain=c["domain"], path=c["path"], tls="1" if tls else "0",
                        user=admin_user(), default_pass="0" if setting("admin_hash") else "1",
                        cert=c["cert"], allowed=c["allowed_ips"], url=cli_url(os.environ.get("WG_IP", "")))
            print(vals.get(k, ""))
        elif cmd == "set-port":
            p = num(a[0] if a else "", 0, 1, 65535, "port")
            if not p:
                raise Err("usage: set-port <1-65535>")
            if p != c["port"] and not port_free(p):
                raise Err(f"port {p} is already in use on this server")
            set_setting("panel_port", p); print(f"Panel port set to {p}")
        elif cmd == "set-domain":
            d = (a[0] if a else "").strip().lower()
            if d in ("-", "none"):
                d = ""
            if d and not re.fullmatch(r"[a-z0-9]([a-z0-9.\-]*[a-z0-9])?", d):
                raise Err("invalid domain")
            set_setting("panel_domain", d); print(f"Domain set to: {d or '(none)'}")
        elif cmd == "set-path":
            p = (a[0] if a else "").strip().strip("/")
            if p == "random":
                p = secrets.token_hex(6)
            if p in ("-", "none"):
                p = ""
            if p and (not re.fullmatch(r"[A-Za-z0-9_\-]{3,40}", p) or p in ("api", "sub")):
                raise Err("path must be 3-40 chars of A-Z a-z 0-9 _ - (and not 'api' or 'sub')")
            set_setting("panel_path", p); print(f"Secret path set to: /{p}" if p else "Secret path removed")
        elif cmd in ("set-user", "set-pass"):
            v = a[0] if a else ""
            if cmd == "set-user":
                if not re.fullmatch(r"[A-Za-z0-9_.\-]{3,32}", v):
                    raise Err("username must be 3-32 chars of A-Z a-z 0-9 _ . -")
                set_setting("admin_user", v)
            else:
                if len(v) < 10 or v == ADMIN_PASS:
                    raise Err("password must be at least 10 characters and not the default")
                set_setting("admin_hash", hash_pw(v))
            set_setting("sess_ver", secrets.token_hex(8)); print("Saved. All logged-in sessions were invalidated.")
        elif cmd == "set-cert":
            if len(a) < 2:
                raise Err("usage: set-cert <fullchain.pem> <privkey.pem>")
            try:
                ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER).load_cert_chain(a[0], a[1])
            except Exception as e:
                raise Err(f"certificate/key not valid: {e}")
            set_setting("tls_cert", a[0]); set_setting("tls_key", a[1]); print("HTTPS enabled")
        elif cmd == "clear-cert":
            set_setting("tls_cert", ""); set_setting("tls_key", ""); print("HTTPS disabled")
        elif cmd == "set-allow":
            v = (a[0] if a else "").strip()
            v = "" if v in ("-", "none", "any") else check_cidrs(v, "allowed IPs")
            set_setting("allowed_ips", v); print(f"Allowed IPs: {v or 'any'}")
        elif cmd == "reset":
            for k in ("panel_port", "panel_domain", "panel_path", "tls_cert", "tls_key", "allowed_ips", "admin_user", "admin_hash"):
                x("DELETE FROM settings WHERE k=?", (k,))
            set_setting("sess_ver", secrets.token_hex(8))
            print(f"Security settings reset. Login: {ADMIN_USER} / password written in the file, port {PANEL_PORT}.")
        else:
            raise Err(f"unknown command: {cmd}")
    except Err as e:
        print(f"Error: {e}", file=sys.stderr)
        return 1
    return 0


# ------------------------------ اجرا ------------------------------

class PanelHandler(WSGIRequestHandler):
    def log_request(self, code="-", size="-"):
        # Request paths contain the secret admin prefix or the subscription token.
        self.log("info", "HTTP %s", code)


class PanelServer(ThreadedWSGIServer):
    """Keep TLS negotiation out of the accept loop. Bound active connections."""
    def __init__(self, host, port, application, tls):
        self.tls_stamp = _tls_stamp(tls) if tls else None
        ctx = _tls_context(tls) if tls else None
        self._slots = threading.BoundedSemaphore(WEB_LIMIT)
        super().__init__(host, port, application, handler=PanelHandler, ssl_context=None)
        self.ssl_context = ctx  # Werkzeug uses this for wsgi.url_scheme

    def process_request(self, request, client_address):
        if not self._slots.acquire(blocking=False):
            web_count("rejected")
            self.shutdown_request(request)
            return
        with WEB_LOCK:
            WEB["active"] += 1
            WEB["peak"] = max(WEB["peak"], WEB["active"])
        try:
            super().process_request(request, client_address)
        except BaseException:
            self._release()
            raise

    def _release(self):
        with WEB_LOCK:
            WEB["active"] -= 1
        self._slots.release()

    def process_request_thread(self, request, client_address):
        try:
            try:
                if self.ssl_context is not None:
                    request.settimeout(TLS_TIMEOUT)
                    request = self.ssl_context.wrap_socket(
                        request, server_side=True, do_handshake_on_connect=False)
                    request.do_handshake()
                request.settimeout(30)
            except OSError as exc:
                if self.ssl_context is not None:
                    web_count("tls_timeouts" if isinstance(exc, socket.timeout) else "tls_errors")
                request.close()
                return
            super().process_request_thread(request, client_address)
        finally:
            self._release()


def main():
    global _WEB_SERVER
    if "--watch" in sys.argv:
        return watch_main()
    if "--cli" in sys.argv:
        sys.exit(cli(sys.argv[sys.argv.index("--cli") + 1:]))
    if "--reset" in sys.argv:
        for k in ("panel_port", "panel_domain", "panel_path", "tls_cert", "tls_key", "allowed_ips", "admin_user", "admin_hash"):
            x("DELETE FROM settings WHERE k=?", (k,))
        set_setting("sess_ver", secrets.token_hex(8))
        print(f"تنظیمات امنیتی ریست شد. ورود با {ADMIN_USER} و رمز داخل فایل، پورت {PANEL_PORT}.")
        return
    if os.geteuid() != 0 and os.name != "nt":
        log.warning("برای مدیریت اینترفیس‌های وایرگارد باید با root اجرا شود")
    c = panel_cfg()
    tls = tls_files()
    if (c["cert"] or c["key"]) and not tls:
        event("panel",0,"tls","error",True)
        sys.exit("TLS is configured but the certificate or key is missing. Refusing to serve HTTP.")
    if tls:
        try:
            _tls_context(tls)
        except (ValueError, OSError):
            event("panel",0,"tls","error",True)
            sys.exit("TLS certificate or key is invalid. Refusing to serve HTTP.")
    _reserve_existing()
    RUN.update(port=c["port"], tls=bool(tls), cert_mtime=os.path.getmtime(tls[0]) if tls else 0)
    app.config["SESSION_COOKIE_SECURE"] = bool(tls)
    threading.Thread(target=reconcile, daemon=True).start()
    threading.Thread(target=stats_loop, daemon=True).start()
    threading.Thread(target=limit_loop, daemon=True).start()
    threading.Thread(target=sys_loop, daemon=True).start()
    threading.Thread(target=backup_loop, daemon=True).start()
    threading.Thread(target=node_loop, daemon=True).start()
    threading.Thread(target=update_loop, daemon=True).start()
    log.info("SepiPanel %s on %s://%s:%s", PANEL_VERSION, "https" if tls else "http", PANEL_HOST, c["port"])
    with PanelServer(PANEL_HOST, c["port"], app, tls) as server:
        _WEB_SERVER = server
        set_setting("watch_live",json.dumps(dict(port=c["port"],tls=bool(tls))))
        threading.Thread(target=monitor_loop, daemon=True).start()
        try:
            server.serve_forever()
        finally:
            _WEB_SERVER = None


if __name__ == "__main__":
    main()

# ---------------------------------------------------------------------------
# اجرای دائمی (systemd) — فایل /etc/systemd/system/sepipanel.service
#   [Unit]
#   Description=SepiPanel
#   After=network-online.target
#   [Service]
#   WorkingDirectory=/opt/sepipanel
#   ExecStart=/usr/bin/python3 /opt/sepipanel/sepipanel.py
#   Restart=always
#   [Install]
#   WantedBy=multi-user.target
# سپس: systemctl daemon-reload && systemctl enable --now sepipanel
# پیشنهاد: پشت nginx/caddy با HTTPS بگذارید و PUBLIC_URL را تنظیم کنید.
# ---------------------------------------------------------------------------
