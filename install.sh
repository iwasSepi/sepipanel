#!/usr/bin/env bash
# SepiPanel — نصب خودکار تک‌خطی
# نصب:    bash <(curl -fsSL https://raw.githubusercontent.com/iwasSepi/sepipanel/main/install.sh)
# آپدیت:  همان دستور بالا را دوباره اجرا کنید (دیتابیس و رمز حفظ می‌شود)
# حذف:    sepipanel uninstall   (یا: bash <(curl -fsSL .../install.sh) uninstall)
# منو:    sepipanel
# متغیرها: PORT=8080  AWG=1 (نصب AmneziaWG)  XRAY=1 (نصب Xray-core برای VLESS / Shadowsocks / Trojan؛ وگرنه موقع ساخت اینباند خودکار دانلود می‌شود)  OVPN=1 (نصب OpenVPN؛ وگرنه موقع ساخت اینباند خودکار نصب می‌شود)  TOR=1 (نصب Tor برای لوکیشن‌های Tor؛ وگرنه موقع ساخت اولین لوکیشن خودکار نصب می‌شود)  L2TP=1 (نصب xl2tpd+strongSwan؛ وگرنه موقع ساخت اینباند L2TP خودکار نصب می‌شود)  BRANCH=main
set -euo pipefail

# ====== اینجا را با ریپوی خودتان عوض کنید ======
REPO="${REPO:-iwasSepi/sepipanel}"
BRANCH="${BRANCH:-main}"
# ===============================================

DIR=/opt/sepipanel
SVC=/etc/systemd/system/sepipanel.service
WATCH=${SVC%.service}-watch.service
PORT_SET="${PORT:-}"
PORT="${PORT:-8080}"
RAW="https://raw.githubusercontent.com/${REPO}/${BRANCH}/sepipanel.py"

[ "$(id -u)" -eq 0 ] || { echo "لطفاً با root اجرا کنید (sudo -i)"; exit 1; }

if [ "${1:-}" = "uninstall" ]; then
  systemctl disable --now sepipanel-watch 2>/dev/null || true
  systemctl disable --now sepipanel 2>/dev/null || true
  # These proxies depend on the panel for quota and expiration enforcement.
  for cfg in /opt/sepipanel-mt/config/*.py; do
    [ -f "$cfg" ] || continue
    iid=${cfg##*/}; iid=${iid%.py}
    [[ "$iid" =~ ^[0-9]+$ ]] || continue
    systemctl disable --now "sepipanel-mt@$iid.service" || echo "Check sepipanel-mt@$iid.service"
  done
  rm -f "$SVC" "$WATCH"; systemctl daemon-reload
  echo "سرویس حذف شد. پوشهٔ $DIR (شامل دیتابیس) نگه داشته شد؛ برای پاک‌کردن کامل: rm -rf $DIR"
  exit 0
fi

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

echo ">> دانلود پنل..."
mkdir -p "$DIR"
OLD_PASS=""
if [ -f "$DIR/sepipanel.py" ]; then
  OLD_PASS="$(grep -m1 '^ADMIN_PASS' "$DIR/sepipanel.py" | sed -E 's/^ADMIN_PASS[^"]*"([^"]*)".*/\1/')"
  OLD_PORT="$(grep -m1 '^PANEL_PORT' "$DIR/sepipanel.py" | sed -E 's/^PANEL_PORT[^0-9]*([0-9]+).*/\1/')"
  [ -n "${OLD_PORT:-}" ] && [ -z "${PORT_SET:-}" ] && PORT="${OLD_PORT}"
fi
# Stage both files before replacing a working installation.
stage=$(mktemp -d "$DIR/.update.XXXXXXXX")
menu=$(mktemp /usr/local/bin/.sepipanel.XXXXXXXX)
trap 'rm -rf -- "$stage"; rm -f -- "$menu"' EXIT
curl -fsSL --max-time 120 "$RAW" -o "$stage/sepipanel.py"
curl -fsSL --max-time 90 "https://raw.githubusercontent.com/${REPO}/${BRANCH}/sepipanel.sh" -o "$menu"
bash -n "$menu"
grep -q '^backup_db()' "$menu"
grep -q '^def main()' "$stage/sepipanel.py"
grep -q '^def watch_main()' "$stage/sepipanel.py"
FRESH=0; [ -z "$OLD_PASS" ] && FRESH=1
if [ -n "$OLD_PASS" ] && [ "$OLD_PASS" != "ChangeMe-123" ]; then
  PASS="$OLD_PASS"
else
  PASS="$(python3 -c 'import secrets; print(secrets.token_hex(12))')"
fi
PANEL_PASSWORD="$PASS" /usr/bin/python3 - "$stage/sepipanel.py" "$PORT" <<'PYEOF'
import json, os, re, sys
from pathlib import Path
from werkzeug.serving import ThreadedWSGIServer
from flask import Flask
if not hasattr(Flask, "get"):
    sys.exit("SepiPanel requires Flask 2.0+")
path, port = Path(sys.argv[1]), int(sys.argv[2])
if not 1 <= port <= 65535:
    sys.exit("Invalid panel port")
source = path.read_text(encoding="utf-8")
for key, value in (("ADMIN_PASS", json.dumps(os.environ["PANEL_PASSWORD"])), ("PANEL_PORT", str(port))):
    source, count = re.subn("^" + key + r"[ \t]*=.*$", lambda m: f"{key}     = {value}", source, flags=re.M)
    if count != 1:
        sys.exit("Invalid panel source")
compile(source, str(path), "exec")
path.write_text(source, encoding="utf-8")
PYEOF
chmod 600 "$stage/sepipanel.py"
chmod 755 "$menu"
if [ -f "$DIR/sepipanel.db" ]; then
  bash "$menu" backup
  /usr/bin/python3 - "$DIR/sepipanel.db" <<'CHECKTLS'
import sqlite3, ssl, sys
from pathlib import Path
db = sqlite3.connect(Path(sys.argv[1]).resolve().as_uri()+"?mode=ro", uri=True)
settings = dict(db.execute("SELECT k,v FROM settings WHERE k IN ('tls_cert','tls_key')"))
db.close()
if any(settings.values()):
    try:
        ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER).load_cert_chain(settings["tls_cert"], settings["tls_key"])
    except (OSError, ValueError, KeyError):
        sys.exit("Configured TLS files missing or invalid. Repair TLS before update. Panel left untouched.")
CHECKTLS
fi
mv -f "$stage/sepipanel.py" "$DIR/sepipanel.py"
mv -f "$menu" /usr/local/bin/sepipanel
echo "${REPO} ${BRANCH}" > "$DIR/.repo"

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
if [ "$FRESH" = "1" ] && [ -z "$(python3 "$DIR/sepipanel.py" --cli get path)" ]; then
  python3 "$DIR/sepipanel.py" --cli set-path random >/dev/null   # مسیر مخفی تصادفی
fi
systemctl restart sepipanel
systemctl restart sepipanel-watch

sleep 2
IP="$(curl -4 -fsS --max-time 5 https://api.ipify.org 2>/dev/null || hostname -I | awk '{print $1}')"
export WG_IP="$IP"
CLI="python3 $DIR/sepipanel.py --cli"
FPORT="$($CLI get port)"
if [ "$($CLI get default_pass)" = "1" ]; then SHOWPASS="$PASS"; else SHOWPASS="(توسط شما تغییر کرده)"; fi
if command -v ufw >/dev/null && grep -q "Status: active" < <(ufw status 2>/dev/null); then
  ufw allow "${FPORT}/tcp" >/dev/null || true
fi

if systemctl is-active --quiet sepipanel; then
  echo
  echo "=========================================="
  echo " SepiPanel نصب شد ✔"
  echo " آدرس:      $($CLI get url)"
  echo " نام کاربری: $($CLI get user)"
  echo " رمز:       ${SHOWPASS}"
  echo "=========================================="
  echo " منوی مدیریت در ترمینال:  sepipanel"
  echo " (تغییر پورت/دامنه/SSL/رمز/مسیر مخفی، بکاپ، آپدیت و ...)"
  echo " لاگ:   journalctl -u sepipanel -f"
  echo " نکته: پورت‌های UDP اینباندهای وایرگارد را هم در فایروال/پنل هاستینگ باز کنید."
  echo "       برای اینباند L2TP پورت‌های UDP ‏500 و 4500 و برای OpenVPN و اینباندهای Xray (VLESS/Shadowsocks/Trojan) پورت اینباند را باز کنید (یا گزینهٔ فایروال خودکار را فعال کنید)."
else
  echo "سرویس بالا نیامد؛ لاگ: journalctl -u sepipanel -e"
  exit 1
fi
