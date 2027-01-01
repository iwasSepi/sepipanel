#!/usr/bin/env bash
# SepiPanel — terminal management menu (installed as /usr/local/bin/sepipanel)
# Usage:  sepipanel            -> interactive menu
#         sepipanel info | start | stop | restart | status | log | update | uninstall

DIR=/opt/sepipanel
PY="python3 $DIR/sepipanel.py --cli"
SVC=sepipanel
R=$'\e[31m'; G=$'\e[32m'; Y=$'\e[33m'; B=$'\e[36m'; N=$'\e[0m'

[ "$(id -u)" -eq 0 ] || { echo "${R}Run as root (sudo sepipanel)${N}"; exit 1; }
[ -f "$DIR/sepipanel.py" ] || { echo "${R}SepiPanel is not installed in $DIR${N}"; exit 1; }

pub_ip() { curl -4 -fsS --max-time 5 https://api.ipify.org 2>/dev/null || hostname -I | awk '{print $1}'; }
cli() { WG_IP="${WG_IP:-$(pub_ip)}" $PY "$@"; }
pause() { echo; read -rp "Press Enter to continue..." _; }
ok()  { echo "${G}$*${N}"; }
err() { echo "${R}$*${N}"; }
restart_svc() { systemctl restart $SVC && sleep 1.5 && { systemctl is-active --quiet $SVC && ok "Panel restarted." || err "Panel failed to start: journalctl -u $SVC -e"; }; }
ask() { local v; read -rp "$1" v; echo "$v"; }

fw_open() {  # $1=port $2=proto
  command -v ufw >/dev/null && ufw status 2>/dev/null | grep -q "Status: active" && ufw allow "$1/$2" >/dev/null && echo "ufw: opened $1/$2"
}
fw_close() {
  command -v ufw >/dev/null && ufw status 2>/dev/null | grep -q "Status: active" && ufw delete allow "$1/$2" >/dev/null 2>&1
}

show_info() {
  echo "${B}---------------- Panel info ----------------${N}"
  cli info
  echo "${B}--------------------------------------------${N}"
  systemctl is-active --quiet $SVC && ok "Service: running" || err "Service: NOT running"
}

change_credentials() {
  echo "1) Change username   2) Change password   3) Both   0) Back"
  case "$(ask 'Select: ')" in
    1) u=$(ask 'New username: '); cli set-user "$u" && restart_svc ;;
    2) read -rsp "New password (min 10 chars): " p; echo; cli set-pass "$p" && restart_svc ;;
    3) u=$(ask 'New username: '); read -rsp "New password (min 10 chars): " p; echo
       cli set-user "$u" && cli set-pass "$p" && restart_svc ;;
  esac
}

change_port() {
  old=$(cli get port)
  echo "Current port: $old"
  p=$(ask 'New port (1-65535, empty = cancel): ')
  [ -z "$p" ] && return
  if cli set-port "$p"; then
    fw_open "$p" tcp; [ "$old" != "$p" ] && fw_close "$old" tcp
    restart_svc
    echo; cli info | head -1
  fi
}

ssl_for_domain() {
  d=$(ask 'Domain (must point to this server, port 80 must be free): ')
  [ -z "$d" ] && return
  e=$(ask 'Email for Let'"'"'s Encrypt: ')
  command -v certbot >/dev/null || { apt-get update -y && apt-get install -y certbot; }
  fw_open 80 tcp
  if certbot certonly --standalone --preferred-challenges http --non-interactive --agree-tos -m "$e" -d "$d"; then
    cli set-domain "$d" && cli set-cert "/etc/letsencrypt/live/$d/fullchain.pem" "/etc/letsencrypt/live/$d/privkey.pem" && restart_svc
    echo; cli info | head -1
  else
    err "certbot failed. Check DNS (A record -> this server) and that port 80 is reachable and free."
  fi
}

change_domain() {
  echo "1) New domain + get free SSL (Let's Encrypt)"
  echo "2) Set domain only (no SSL changes)"
  echo "3) Remove domain"
  echo "4) Use my own certificate files"
  echo "5) Disable HTTPS"
  echo "6) Renew certificate now"
  echo "0) Back"
  case "$(ask 'Select: ')" in
    1) ssl_for_domain ;;
    2) d=$(ask 'Domain: '); cli set-domain "$d" && restart_svc ;;
    3) cli set-domain - && restart_svc ;;
    4) c=$(ask 'Path to fullchain.pem: '); k=$(ask 'Path to privkey.pem: '); cli set-cert "$c" "$k" && restart_svc ;;
    5) cli clear-cert && restart_svc ;;
    6) certbot renew --force-renewal && restart_svc ;;
  esac
}

change_path() {
  echo "Current: /$(cli get path)"
  echo "1) Random secret path   2) Custom path   3) Remove path   0) Back"
  case "$(ask 'Select: ')" in
    1) cli set-path random && restart_svc; echo; cli info | head -1 ;;
    2) p=$(ask 'Path (A-Z a-z 0-9 _ -): '); cli set-path "$p" && restart_svc; echo; cli info | head -1 ;;
    3) cli set-path - && restart_svc ;;
  esac
}

change_allow() {
  echo "Current: $(cli get allowed)"
  echo "Only these IPs/CIDRs will be able to open the panel (client /sub/ links stay public)."
  echo "${Y}Warning: a wrong value can lock you out. Fix with option 'Reset security settings'.${N}"
  v=$(ask 'IPs/CIDRs comma-separated (empty = cancel, - = allow all): ')
  [ -z "$v" ] && return
  cli set-allow "$v" && restart_svc
}

reset_security() {
  [ "$(ask 'Reset port/domain/path/SSL/IP-limit/login to defaults? (y/N): ')" = "y" ] || return
  cli reset && restart_svc && { echo; cli info; }
}

doctor() {
  systemctl show sepipanel-watch -p ActiveState -p SubState -p NRestarts
  systemctl show "$SVC" -p ActiveState -p SubState -p NRestarts -p TasksCurrent -p TasksMax -p MemoryCurrent -p LimitNOFILE
  python3 - "$DIR" <<'PYEOF'
import ast, os, socket, sqlite3, ssl, sys, time
from pathlib import Path

root = Path(sys.argv[1])
try:
    tree = ast.parse((root / "sepipanel.py").read_text(encoding="utf-8"))
    defaults = {n.targets[0].id: ast.literal_eval(n.value) for n in tree.body
                if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)
                and n.targets[0].id in ("PANEL_PORT", "PANEL_VERSION")}
    db = sqlite3.connect((root / "sepipanel.db").as_uri() + "?mode=ro", uri=True, timeout=2)
    try:
        cfg = dict(db.execute("SELECT k,v FROM settings WHERE k IN ('panel_port','tls_cert','tls_key','panel_domain')"))
    finally:
        db.close()
    port = int(cfg.get("panel_port") or defaults["PANEL_PORT"])
    tls = all(os.path.isfile(cfg.get(k) or "") for k in ("tls_cert", "tls_key"))
    if (cfg.get("tls_cert") or cfg.get("tls_key")) and not tls:
        sys.exit("TLS configured but at least one file is missing. Check certificate paths.")
except Exception as exc:
    sys.exit("Cannot read local settings: " + type(exc).__name__)
print("Version:", defaults.get("PANEL_VERSION"), "Internal TLS:", tls)
print("Local HTTP 404 is expected for this dummy subscription.")
phase = "TCP"
start = time.monotonic()
try:
    with socket.create_connection(("127.0.0.1", port), timeout=4) as raw:
        conn = raw
        if tls:
            phase = "TLS"
            # Only a loopback liveness check. Never send credentials or follow redirects.
            ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
            ctx.check_hostname = False
            ctx.verify_mode = ssl.CERT_NONE
            conn = ctx.wrap_socket(raw, server_hostname=cfg.get("panel_domain") or "localhost")
        with conn:
            phase = "HTTP"
            conn.sendall(b"GET /sub/diagnostic-no-user HTTP/1.0\r\nHost: localhost\r\nConnection: close\r\n\r\n")
            with conn.makefile("rb") as stream:
                fields = stream.readline(128).split()
                marked = False
                for _ in range(64):
                    header = stream.readline(4096).strip()
                    if not header:
                        break
                    if header.lower() == b"x-sepi-probe: ok":
                        marked = True
            status = fields[1].decode("ascii") if len(fields)>1 and fields[1].isdigit() else "invalid"
            print("HTTP", status, "%.3fs" % (time.monotonic() - start))
            sys.exit(0 if status == "404" and marked else 1)
except Exception as exc:
    sys.exit(phase + " failed: " + type(exc).__name__)
PYEOF
}

backup_db() {
  python3 - "$DIR/sepipanel.db" /root/sepipanel-backups <<'PYEOF'
import os, sqlite3, sys, tempfile, time
from contextlib import closing
from pathlib import Path

source, folder = map(Path, sys.argv[1:])
folder.mkdir(mode=0o700, parents=True, exist_ok=True)
deadline = time.monotonic() + 120
def progress(status, remaining, total):
    if time.monotonic() > deadline:
        raise TimeoutError("Database backup timed out")

with closing(sqlite3.connect(source.as_uri() + "?mode=ro", uri=True, timeout=5)) as db:
    db.execute("SELECT 1 FROM settings LIMIT 1")
    fd, dest = tempfile.mkstemp(dir=str(folder), prefix=time.strftime("sepipanel-%Y%m%d-%H%M%S-"), suffix=".db")
    os.close(fd)
    try:
        with closing(sqlite3.connect(dest)) as copy:
            db.backup(copy, pages=256, progress=progress)
            if copy.execute("PRAGMA quick_check").fetchall() != [("ok",)]:
                raise RuntimeError("Backup failed quick_check")
    except BaseException:
        os.unlink(dest)
        raise
print("Verified backup:", dest)
PYEOF
}

restore_db() (
  local f stage db
  ls -1 /root/sepipanel-backups 2>/dev/null
  f=$(ask 'Full path of backup file to restore (empty = cancel): ')
  [ -n "$f" ] || return 0
  [ -f "$f" ] || { err "File not found"; return 1; }
  db="$DIR/sepipanel.db"
  stage=$(mktemp -d "$DIR/.restore.XXXXXXXX") || return 1
  # Validate a consistent copy before taking the running panel offline.
  if ! python3 - "$f" "$stage/restore.db" "$db" <<'PYEOF'
import os, sqlite3, sys, time
from contextlib import closing
from pathlib import Path

source, target, live = map(Path, sys.argv[1:])
if live.exists() and source.samefile(live):
    sys.exit("Choose a backup, not the running database.")
deadline = time.monotonic() + 120
def progress(status, left, total):
    if time.monotonic() > deadline:
        raise TimeoutError("Restore timed out")
with closing(sqlite3.connect(source.resolve().as_uri()+"?mode=ro", uri=True, timeout=5)) as db:
    with closing(sqlite3.connect(str(target))) as copy:
        os.chmod(target, 0o600)
        db.backup(copy, pages=256, progress=progress)
        copy.execute("PRAGMA journal_mode=DELETE")
        for query in ("SELECT k,v FROM settings", "SELECT id,name,token FROM clients",
                      "SELECT id,name,port FROM inbounds", "SELECT client_id,inbound_id FROM client_inbound"):
            copy.execute(query+" LIMIT 1")
        if copy.execute("PRAGMA quick_check").fetchall() != [("ok",)] or copy.execute("PRAGMA foreign_key_check").fetchone():
            sys.exit("Database integrity check failed.")
PYEOF
  then
    rm -rf -- "$stage"
    err "Backup validation failed. No changes made."
    return 1
  fi
  # The watchdog also writes to SQLite. Pause it until the restored file is final.
  if systemctl is-active --quiet sepipanel-watch; then
    if ! systemctl stop sepipanel-watch; then
      rm -rf -- "$stage"
      err "Could not stop the monitor. No changes made."
      return 1
    fi
    trap 'systemctl start sepipanel-watch || err "Check sepipanel-watch.service."' EXIT
  fi
  if ! systemctl stop "$SVC"; then
    rm -rf -- "$stage"
    err "Could not stop panel. No changes made."
    return 1
  fi
  if [ -e "$db-wal" ] || [ -e "$db-journal" ] || [ -e "$db-shm" ] ||
     ! cp -- "$db" "$stage/previous.db" || ! chmod 600 "$stage/previous.db" ||
     ! mv -fT -- "$stage/previous.db" "$db.before-restore" ||
     ! mv -fT -- "$stage/restore.db" "$db"; then
    rm -rf -- "$stage"
    systemctl start "$SVC"
    err "Restore cancelled. Check database files and disk space."
    return 1
  fi
  rm -rf -- "$stage"
  if systemctl start "$SVC" && sleep 2 && systemctl is-active --quiet "$SVC"; then
    ok "Restored. Previous database: $db.before-restore"
    return 0
  fi
  err "Panel failed to start. Attempting to restore the previous database."
  if systemctl stop "$SVC" && [ ! -e "$db-wal" ] && [ ! -e "$db-journal" ] && [ ! -e "$db-shm" ] &&
     mv -fT -- "$db.before-restore" "$db" && systemctl start "$SVC"; then
    err "Previous database restored."
  else
    err "Manual recovery required. Check $DIR and the service log."
  fi
  return 1
)


enable_bbr() {
  if sysctl net.ipv4.tcp_congestion_control 2>/dev/null | grep -q bbr; then ok "BBR is already enabled."; return; fi
  grep -q "tcp_congestion_control=bbr" /etc/sysctl.conf 2>/dev/null || {
    echo "net.core.default_qdisc=fq" >> /etc/sysctl.conf
    echo "net.ipv4.tcp_congestion_control=bbr" >> /etc/sysctl.conf; }
  sysctl -p >/dev/null 2>&1
  sysctl net.ipv4.tcp_congestion_control | grep -q bbr && ok "BBR enabled." || err "BBR not available on this kernel."
}

open_ports() {
  p=$(ask 'Port number to open: '); pr=$(ask 'Protocol (tcp/udp) [udp]: '); pr=${pr:-udp}
  case "$p$pr" in *[!0-9a-z]*|"") err "Invalid"; return;; esac
  fw_open "$p" "$pr" || echo "ufw is not active (nothing changed). If you use another firewall/cloud panel, open it there."
}

do_update() {
  r=$(cat $DIR/.repo 2>/dev/null)
  [ -z "$r" ] && { err "Repo info not found ($DIR/.repo)."; return; }
  set -- $r
  echo "Updating from github.com/$1 ($2) ..."
  local installer
  installer=$(curl -fsSL --max-time 90 "https://raw.githubusercontent.com/$1/$2/install.sh") || return 1
  [ -n "$installer" ] && bash -n -c "$installer" || return 1
  REPO="$1" BRANCH="$2" bash -c "$installer"
}

do_uninstall() {
  [ "$(ask 'Remove the panel service and the sepipanel command? (y/N): ')" = "y" ] || return
  systemctl disable --now sepipanel-watch 2>/dev/null; rm -f /etc/systemd/system/sepipanel-watch.service
  systemctl disable --now $SVC 2>/dev/null; rm -f /etc/systemd/system/sepipanel.service; systemctl daemon-reload
  # These proxies depend on the panel for quota and expiration enforcement.
  for cfg in /opt/sepipanel-mt/config/*.py; do
    [ -f "$cfg" ] || continue
    iid=${cfg##*/}; iid=${iid%.py}
    [[ "$iid" =~ ^[0-9]+$ ]] || continue
    systemctl disable --now "sepipanel-mt@$iid.service" || echo "Check sepipanel-mt@$iid.service"
  done
  ok "Service removed. Data kept in $DIR (delete with: rm -rf $DIR). VPN configs (WireGuard/OpenVPN/Xray/L2TP) are untouched."
  rm -f /usr/local/bin/sepipanel; exit 0
}

menu() {
  while true; do
    clear
    st=$(systemctl is-active --quiet $SVC && echo "${G}running${N}" || echo "${R}stopped${N}")
    echo "${B}=============== SepiPanel ===============${N}"
    echo " Status: $st"
    echo "  1) Show panel info (URL / login / port)"
    echo "  2) Change username / password"
    echo "  3) Change panel port"
    echo "  4) Domain & SSL (new domain, certificate, HTTPS)"
    echo "  5) Secret path (hide the panel URL)"
    echo "  6) Restrict panel to specific IPs"
    echo "  7) Reset security settings (if locked out)"
    echo " ---------------------------------------"
    echo "  8) Start      9) Stop      10) Restart"
    echo " 11) Service status        12) View logs (live)"
    echo " ---------------------------------------"
    echo " 13) Backup database       14) Restore database"
    echo " 15) Enable BBR            16) Open firewall port"
    echo " 17) Update panel          18) Uninstall"
    echo " 19) Diagnose local web service"
    echo "  0) Exit"
    echo "${B}=======================================${N}"
    case "$(ask 'Select: ')" in
      1) show_info; pause ;;
      2) change_credentials; pause ;;
      3) change_port; pause ;;
      4) change_domain; pause ;;
      5) change_path; pause ;;
      6) change_allow; pause ;;
      7) reset_security; pause ;;
      8) systemctl start $SVC && ok "Started."; pause ;;
      9) systemctl stop $SVC && ok "Stopped."; pause ;;
      10) restart_svc; pause ;;
      11) systemctl status $SVC --no-pager; pause ;;
      12) journalctl -u $SVC -f -n 50 ;;
      13) backup_db; pause ;;
      14) restore_db; pause ;;
      15) enable_bbr; pause ;;
      16) open_ports; pause ;;
      17) do_update; pause ;;
      18) do_uninstall ;;
      19) doctor; pause ;;
      0) exit 0 ;;
    esac
  done
}

case "${1:-menu}" in
  menu)      menu ;;
  info)      show_info ;;
  doctor)    doctor ;;
  start)     systemctl start $SVC && ok "Started." ;;
  stop)      systemctl stop $SVC && ok "Stopped." ;;
  restart)   restart_svc ;;
  status)    systemctl status $SVC --no-pager ;;
  log|logs)  journalctl -u $SVC -f -n 50 ;;
  update)    do_update ;;
  uninstall) do_uninstall ;;
  backup)    backup_db ;;
  reset)     reset_security ;;
  *) echo "Usage: sepipanel [info|doctor|start|stop|restart|status|log|update|backup|reset|uninstall]" ;;
esac
