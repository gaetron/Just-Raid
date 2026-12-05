#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
JUST RAID - replica additiva primaria -> secondarie con interfaccia web cyberpunk.

  * Nessuna dipendenza esterna (solo libreria standard di Python 3.8+).
  * Le unita' PRIMARIE non vengono mai formattate ne' modificate: vengono solo lette.
  * Le unita' SECONDARIE vengono formattate (con conferma) SOLO la prima volta che
    vengono aggiunte, con lo stesso filesystem della primaria.
  * Ad ogni ciclo i file presenti sulla primaria e mancanti (o piu' vecchi) sulla
    secondaria vengono copiati e, se l'opzione e' attiva (predefinito), i file e le cartelle
    cancellati dalla primaria vengono cancellati anche dalla secondaria. Le cancellazioni
    sono protette: non avvengono se la primaria e' vuota o illeggibile, o se sono troppe
    (oltre il 30% della secondaria) senza una conferma esplicita.

Avvio (servono i permessi di root per formattare e montare):
    sudo python3 justraid.py
    sudo python3 justraid.py --port 8480 --host 0.0.0.0
    sudo python3 justraid.py --reset-credentials
    sudo python3 justraid.py --install-service   (sempre acceso, parte da solo all'accensione)
    sudo python3 justraid.py --uninstall-service

Al primo avvio chiede di scegliere nome utente e password (da terminale; se non c'e'
un terminale, dal browser). Tutto e' salvato in config.json nella cartella dati
(/var/lib/justraid come root): credenziali (password solo come hash), unita' primarie e
secondarie, orario di check, opzioni, storico e versione del programma.

Dal terminale, al primo avvio, propone di installarsi come servizio di sistema (systemd):
resta acceso anche con il terminale chiuso, riparte da solo quando il server si riaccende
(per esempio dopo un blackout) e, se il check pianificato e' stato saltato perche' il
server era spento, lo esegue appena possibile.
"""

import argparse
import base64
import collections
import copy
import datetime as dt
import errno
import hashlib
import hmac
import json
import logging
import logging.handlers
import os
import platform
import re
import secrets
import shutil
import socket
import stat
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse

VERSION = "1.4.0"

# >>> LINK DI AGGIORNAMENTO <<<
# Link "raw" del file nel repository GitHub (il link normale /blob/ non va bene:
# deve essere raw.githubusercontent.com).
# Un link che contiene la parola DUMMY viene ignorato.
UPDATE_URL = "https://raw.githubusercontent.com/gaetron/Just-Raid/main/justraid.py"

IS_ROOT = hasattr(os, "geteuid") and os.geteuid() == 0
MOUNT_BASE = "/mnt/justraid"
CHUNK = 4 * 1024 * 1024
TMP_SUFFIX = ".justraid-tmp"
EXCLUDE_NAMES = {"lost+found", "$RECYCLE.BIN", "System Volume Information"}
FORBIDDEN_PRIMARY = ["/proc", "/sys", "/dev", "/run", "/boot", MOUNT_BASE]
TIME_RE = re.compile(r"^([01]\d|2[0-3]):[0-5]\d$")
LABEL_RE = re.compile(r"^JUSTRAID\d+$")
BLOCKED_FS = {"swap", "linux_raid_member", "LVM2_member", "crypto_LUKS", "zfs_member",
              "isw_raid_member", "ddf_raid_member", "bcache"}

# filesystem formattabili automaticamente -> (pacchetto che fornisce mkfs)
MKFS_SUPPORTED = {
    "ext2": "e2fsprogs", "ext3": "e2fsprogs", "ext4": "e2fsprogs",
    "xfs": "xfsprogs", "btrfs": "btrfs-progs", "ntfs": "ntfs-3g",
    "exfat": "exfatprogs", "vfat": "dosfstools", "f2fs": "f2fs-tools",
}

DATA_DIR = None
STORE = None
MEM = None
log = logging.getLogger("justraid")


class UserError(Exception):
    """Errore comprensibile da mostrare all'utente."""


class Cancelled(Exception):
    pass


class NoSpace(Exception):
    pass


# ----------------------------------------------------------------------------
# Utilita'
# ----------------------------------------------------------------------------

def safe(s):
    return str(s).encode("utf-8", "backslashreplace").decode("utf-8")


def L(level, msg):
    getattr(log, level)(safe(msg))


def run(cmd, timeout=30, input_text=None):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, input=input_text,
                           env=dict(os.environ, LC_ALL="C"), errors="replace")
        return p.returncode, p.stdout, p.stderr
    except FileNotFoundError:
        return 127, "", "comando non trovato: " + cmd[0]
    except subprocess.TimeoutExpired:
        return 124, "", "timeout: " + " ".join(cmd)


class MemHandler(logging.Handler):
    def __init__(self):
        super().__init__()
        self.buf = collections.deque(maxlen=1500)

    def emit(self, record):
        try:
            self.buf.append({"t": record.created, "l": record.levelname, "m": record.getMessage()})
        except Exception:
            pass


def hash_pw(pw, salt=None, iters=200000):
    salt = salt or secrets.token_bytes(16)
    h = hashlib.pbkdf2_hmac("sha256", pw.encode("utf-8"), salt, iters)
    return {"salt": salt.hex(), "hash": h.hex(), "iter": iters}


def check_pw(pw, rec):
    if not rec:
        return False
    try:
        h = hashlib.pbkdf2_hmac("sha256", pw.encode("utf-8"), bytes.fromhex(rec["salt"]), int(rec["iter"]))
        return hmac.compare_digest(h.hex(), rec["hash"])
    except Exception:
        return False


USER_RE = re.compile(r"^[A-Za-z0-9._-]{3,32}$")
SETUP_LOCK = threading.Lock()


def validate_credentials(user, pw):
    if not USER_RE.match(user or ""):
        raise UserError("Nome utente: da 3 a 32 caratteri tra lettere, numeri, punto, trattino e underscore")
    if len(pw or "") < 8:
        raise UserError("La password deve avere almeno 8 caratteri")
    if len(pw) > 200:
        raise UserError("Password troppo lunga (massimo 200 caratteri)")


def check_auth(user, pw, rec):
    if not rec:
        return False
    ok_pw = check_pw(pw, rec)
    ok_user = hmac.compare_digest(user.encode("utf-8"), str(rec.get("username", "")).encode("utf-8"))
    return ok_user and ok_pw


def parse_version(s):
    return tuple(int(x) for x in re.findall(r"\d+", s)[:4])


# ----------------------------------------------------------------------------
# Configurazione persistente
# ----------------------------------------------------------------------------

def default_config():
    return {
        "schema": 1,
        "app_version": None,
        "auth": None,
        "auto_primary_done": False,
        "service": {"declined": False},
        "last_scheduled_run": None,
        "counters": {"p": 0, "s": 0},
        "primaries": [],
        "secondaries": [],
        "schedule": {"enabled": True, "time": "03:00", "days": [0, 1, 2, 3, 4, 5, 6], "clock_format": "24"},
        "settings": {"update_url": "", "auto_update": True, "update_interval_h": 6, "update_modified": True,
                     "mirror_deletes": True},
        "history": [],
    }


def merge_defaults(default, loaded):
    out = {}
    for k, v in default.items():
        if k in loaded:
            lv = loaded[k]
            if isinstance(v, dict) and v and isinstance(lv, dict):
                out[k] = merge_defaults(v, lv)
            else:
                out[k] = lv
        else:
            out[k] = copy.deepcopy(v)
    for k, v in loaded.items():
        if k not in default:
            out[k] = v
    return out


class Store:
    def __init__(self, path):
        self.path = path
        self.lock = threading.RLock()
        self.data = self._load()

    def _load(self):
        if os.path.exists(self.path):
            try:
                with open(self.path, "r", encoding="utf-8") as f:
                    loaded = json.load(f)
                if not isinstance(loaded, dict):
                    raise ValueError("formato non valido")
                return merge_defaults(default_config(), loaded)
            except Exception as e:
                bak = self.path + ".corrotto-" + time.strftime("%Y%m%d-%H%M%S")
                try:
                    shutil.copy2(self.path, bak)
                except OSError:
                    pass
                print("ATTENZIONE: configurazione illeggibile (%s). Copia salvata in %s" % (e, bak))
        return default_config()

    def _save_locked(self):
        tmp = self.path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(self.data, f, indent=2, ensure_ascii=False)
            f.flush()
            os.fsync(f.fileno())
        try:
            os.chmod(tmp, 0o600)
        except OSError:
            pass
        os.replace(tmp, self.path)

    def save(self):
        with self.lock:
            self._save_locked()

    def update(self, fn):
        with self.lock:
            fn(self.data)
            self._save_locked()

    def get(self, key):
        with self.lock:
            return copy.deepcopy(self.data[key])

    def snapshot(self):
        with self.lock:
            return copy.deepcopy(self.data)


def set_credentials(user, pw):
    validate_credentials(user, pw)
    rec = hash_pw(pw)
    rec["username"] = user

    def fn(d):
        d["auth"] = rec
        d.pop("password", None)
    STORE.update(fn)


def prompt_credentials():
    import getpass
    print("=" * 62)
    print("  JUST RAID - prima configurazione")
    print("  Scegli nome utente e password per l'interfaccia web")
    print("=" * 62)
    while True:
        try:
            user = input("  Nome utente: ").strip()
            pw = getpass.getpass("  Password (minimo 8 caratteri): ")
            pw2 = getpass.getpass("  Ripeti la password: ")
        except (EOFError, KeyboardInterrupt):
            print("\nConfigurazione annullata.")
            sys.exit(1)
        if pw != pw2:
            print("  Le password non coincidono, riprova.\n")
            continue
        try:
            set_credentials(user, pw)
            break
        except UserError as e:
            print("  " + str(e) + "\n")
    print("  Credenziali salvate in " + STORE.path)
    print("=" * 62)


def startup_config_check(existed, path):
    """Confronta la versione scritta nella config con quella del programma e migra se serve."""
    d = STORE.snapshot()
    old = d.get("app_version") or ("1.0.0" if existed else None)
    if old is None:
        STORE.update(lambda x: x.__setitem__("app_version", VERSION))
        return
    if parse_version(old) > parse_version(VERSION):
        msg = ("La configurazione e' stata scritta da una versione piu' recente (%s) di questa (%s): "
               "non la modifico. Aggiorna il programma." % (old, VERSION))
        print("ATTENZIONE: " + msg)
        L("warning", msg)
        return
    legacy = bool(d.get("password") and not d.get("auth"))
    if parse_version(old) < parse_version(VERSION) or legacy or not d.get("app_version"):
        bak = "%s.bak-v%s" % (path, old)
        if os.path.exists(bak):
            bak += "-" + time.strftime("%Y%m%d-%H%M%S")
        try:
            shutil.copy2(path, bak)
        except OSError:
            bak = "(backup non riuscito)"

        def fn(x):
            if x.get("password") and not x.get("auth"):
                rec = dict(x["password"])
                rec["username"] = "admin"
                x["auth"] = rec
            x.pop("password", None)
            x.pop("network", None)
            x["app_version"] = VERSION
        STORE.update(fn)
        L("info", "Configurazione portata dalla versione %s alla %s (backup: %s)" % (
            old if d.get("app_version") else "precedente (senza numero)", VERSION, bak))


# ----------------------------------------------------------------------------
# Servizio di sistema: sempre acceso, riparte da solo all'accensione (blackout)
# ----------------------------------------------------------------------------

SERVICE_NAME = "justraid"
SERVICE_PATH = "/etc/systemd/system/justraid.service"


def guess_ip():
    try:
        sk = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        sk.connect(("10.255.255.255", 1))     # nessun pacchetto inviato: serve solo a scegliere l'interfaccia
        ip = sk.getsockname()[0]
        sk.close()
        return ip
    except OSError:
        return socket.gethostname()


def _sd_quote(x):
    x = x.replace("%", "%%")
    if re.fullmatch(r"[A-Za-z0-9_./:=@%+,-]+", x):
        return x
    return '"' + x.replace("\\", "\\\\").replace('"', '\\"') + '"'


def service_unit(host, port, data_dir):
    script = os.path.abspath(__file__)
    cmd = " ".join(_sd_quote(x) for x in [sys.executable, script, "--host", host, "--port", str(port),
                                           "--data-dir", data_dir])
    return ("[Unit]\n"
            "Description=JUST RAID - replica primaria/secondarie\n"
            "After=network-online.target local-fs.target\n"
            "Wants=network-online.target\n"
            "\n"
            "[Service]\n"
            "Type=simple\n"
            "ExecStart=%s\n"
            "Restart=always\n"
            "RestartSec=5\n"
            "Environment=PYTHONUNBUFFERED=1\n"
            "\n"
            "[Install]\n"
            "WantedBy=multi-user.target\n") % cmd


def service_active():
    rc, out, _ = run(["systemctl", "is-active", SERVICE_NAME], timeout=15)
    return out.strip() == "active"


def install_service(host, port, data_dir):
    if not IS_ROOT:
        raise UserError("Servono i permessi di root: avvia con sudo")
    if not shutil.which("systemctl") or not os.path.isdir("/run/systemd/system"):
        raise UserError("systemd non e' disponibile su questo sistema")
    with open(SERVICE_PATH, "w", encoding="utf-8") as f:
        f.write(service_unit(host, port, data_dir))
    os.chmod(SERVICE_PATH, 0o644)
    for cmd in (["systemctl", "daemon-reload"], ["systemctl", "enable", SERVICE_NAME]):
        rc, out, err = run(cmd, timeout=60)
        if rc != 0:
            raise UserError("%s non riuscito: %s" % (" ".join(cmd), safe(err or out).strip()))
    verb = "restart" if service_active() else "start"
    rc, out, err = run(["systemctl", verb, SERVICE_NAME], timeout=60)
    if rc != 0:
        raise UserError("systemctl %s non riuscito: %s" % (verb, safe(err or out).strip()))
    for _ in range(10):
        time.sleep(1)
        if service_active():
            return
    raise UserError("Il servizio e' stato installato ma non risulta attivo: guarda 'journalctl -u %s -n 30'"
                    % SERVICE_NAME)


def uninstall_service():
    if not IS_ROOT:
        raise UserError("Servono i permessi di root: avvia con sudo")
    if not os.path.exists(SERVICE_PATH):
        raise UserError("Il servizio non e' installato")
    run(["systemctl", "disable", "--now", SERVICE_NAME], timeout=60)
    try:
        os.remove(SERVICE_PATH)
    except OSError as e:
        raise UserError("Impossibile rimuovere %s: %s" % (SERVICE_PATH, e.strerror or e))
    run(["systemctl", "daemon-reload"], timeout=60)


def service_state():
    return {"installed": os.path.exists(SERVICE_PATH), "systemd": bool(os.environ.get("INVOCATION_ID"))}


# ----------------------------------------------------------------------------
# Dispositivi a blocchi
# ----------------------------------------------------------------------------

def _truthy(v):
    return v in (True, 1, "1", "true", "True")


def lsblk_tree():
    base = "NAME,PATH,SIZE,TYPE,FSTYPE,LABEL,UUID,MODEL,TRAN,RM,"
    err = ""
    for mp in ("MOUNTPOINTS", "MOUNTPOINT"):
        rc, out, e = run(["lsblk", "-J", "-b", "-o", base + mp])
        if rc == 0:
            try:
                return json.loads(out).get("blockdevices", [])
            except ValueError as ex:
                err = str(ex)
        else:
            err = e
    raise UserError("lsblk non disponibile: " + safe(err).strip())


def flatten_devices():
    tree = lsblk_tree()
    nodes = {}

    def walk(n, parent, top):
        path = n.get("path") or ("/dev/" + str(n.get("name")))
        info = nodes.get(path)
        if "mountpoints" in n:
            mps = n.get("mountpoints") or []
        else:
            mps = [n.get("mountpoint")]
        mps = [m for m in mps if m]
        if info is None:
            info = {
                "path": path, "name": n.get("name") or "", "type": n.get("type") or "",
                "size": int(n.get("size") or 0), "fstype": n.get("fstype") or "",
                "label": n.get("label") or "", "uuid": n.get("uuid") or "",
                "model": (n.get("model") or "").strip(), "tran": n.get("tran") or "",
                "rm": _truthy(n.get("rm")), "mountpoints": [], "children": [], "tops": set(),
            }
            nodes[path] = info
        info["mountpoints"] = sorted(set(info["mountpoints"]) | set(mps))
        info["tops"].add(top)
        if parent and path not in nodes[parent]["children"]:
            nodes[parent]["children"].append(path)
        for c in n.get("children") or []:
            walk(c, path, top)

    for d in tree:
        top = d.get("path") or ("/dev/" + str(d.get("name")))
        walk(d, None, top)
    return nodes


_NODES_CACHE = {"ts": 0.0, "nodes": None}
_NODES_LOCK = threading.Lock()


def get_nodes(max_age=0):
    with _NODES_LOCK:
        if _NODES_CACHE["nodes"] is not None and time.time() - _NODES_CACHE["ts"] <= max_age:
            return _NODES_CACHE["nodes"]
        nodes = flatten_devices()
        _NODES_CACHE["nodes"] = nodes
        _NODES_CACHE["ts"] = time.time()
        return nodes


def subtree_mounts(nodes, path, seen=None):
    if seen is None:
        seen = set()
    if path in seen or path not in nodes:
        return []
    seen.add(path)
    res = [m for m in nodes[path]["mountpoints"] if m.startswith("/")]
    for c in nodes[path]["children"]:
        res += subtree_mounts(nodes, c, seen)
    return res


def find_node_by_uuid(nodes, uuid):
    u = (uuid or "").lower()
    if not u:
        return None
    for n in nodes.values():
        if n["uuid"] and n["uuid"].lower() == u and n["type"] in ("part", "disk"):
            return n
    return None


def probe_device(dev):
    """Lettura diretta della firma del filesystem (indipendente da udev)."""
    rc, out, _ = run(["blkid", "-p", "-o", "export", dev], timeout=30)
    if rc != 0:
        return None
    kv = dict(l.split("=", 1) for l in out.splitlines() if "=" in l)
    return {"uuid": kv.get("UUID", ""), "fstype": kv.get("TYPE", ""), "label": kv.get("LABEL", "")}


def resolve_node(nodes, uuid):
    node = find_node_by_uuid(nodes, uuid)
    if node:
        return node
    rc, out, _ = run(["blkid", "-U", uuid], timeout=20)
    if rc == 0 and out.strip():
        return nodes.get(out.strip().splitlines()[0].strip())
    return None


_PINFO = {}


def primary_info(path, max_age=30):
    c = _PINFO.get(path)
    if c and time.time() - c["ts"] <= max_age:
        return c["v"]
    try:
        nodes = get_nodes(8)
    except UserError:
        nodes = {}
    src, fs_mnt = "", ""
    rc, out, _ = run(["findmnt", "-n", "-o", "SOURCE", "-T", path])
    if rc == 0 and out.strip():
        src = re.sub(r"\[.*\]\s*$", "", out.strip().splitlines()[0].strip())
    rc, out, _ = run(["findmnt", "-n", "-o", "FSTYPE", "-T", path])
    if rc == 0 and out.strip():
        fs_mnt = out.strip().splitlines()[0].strip()
    node = nodes.get(src)
    if node is None and src.startswith("/dev/"):
        rs = os.path.realpath(src)
        for p, n in nodes.items():
            if os.path.realpath(p) == rs:
                node = n
                break
    tops = set(node["tops"]) if node else set()
    fs = (node["fstype"] if node and node["fstype"] else fs_mnt)
    if fs == "fuseblk":
        fs = "ntfs"
    v = {"source": src, "fstype": fs, "tops": tops}
    _PINFO[path] = {"ts": time.time(), "v": v}
    return v


def _raw_mounts(nodes, path, seen=None):
    """Tutti i punti di mount sotto path, compreso lo swap attivo ('[SWAP]')."""
    if seen is None:
        seen = set()
    if path in seen or path not in nodes:
        return []
    seen.add(path)
    res = list(nodes[path]["mountpoints"])
    for c in nodes[path]["children"]:
        res += _raw_mounts(nodes, c, seen)
    return res


MEMBER_FS = BLOCKED_FS - {"swap"}
MIN_CLONE_DISK = 8 * 1024 ** 3


def list_candidates(cfg, nodes):
    protected = set()
    for p in cfg["primaries"]:
        if os.path.isdir(p["path"]):
            protected |= primary_info(p["path"])["tops"]
    protected |= primary_info("/")["tops"]
    registered = {s["uuid"].lower() for s in cfg["secondaries"] if s.get("uuid")}
    out = []
    for path in sorted(nodes):
        n = nodes[path]
        if n["type"] not in ("disk", "part"):
            continue
        reason = ""
        mounts = subtree_mounts(nodes, path)
        if n["type"] == "disk" and n["children"]:
            reason = "il disco ha partizioni: scegli una partizione"
        elif mounts:
            reason = "montata su " + mounts[0]
        elif n["tops"] & protected:
            reason = "stesso disco della primaria o del sistema"
        elif n["uuid"] and n["uuid"].lower() in registered:
            reason = "gia' registrata"
        elif n["fstype"] in BLOCKED_FS:
            reason = "contiene " + n["fstype"]
        elif n["size"] < 64 * 1024 * 1024:
            reason = "troppo piccola"
        whole_ok, whole_reason = False, ""
        if n["type"] == "disk":
            kids = [nodes[c] for c in n["children"] if c in nodes]
            if n["tops"] & protected:
                whole_reason = "stesso disco della primaria o del sistema"
            elif subtree_mounts(nodes, path):
                whole_reason = "ha partizioni montate"
            elif "[SWAP]" in _raw_mounts(nodes, path):
                whole_reason = "ha uno swap attivo"
            elif n["fstype"] in MEMBER_FS or any(k["fstype"] in MEMBER_FS for k in kids):
                whole_reason = "contiene membri RAID/LVM/LUKS"
            elif any((x["uuid"] or "").lower() in registered for x in [n] + kids if x["uuid"]):
                whole_reason = "gia' registrata"
            elif n["size"] < MIN_CLONE_DISK:
                whole_reason = "troppo piccolo per un clone avviabile (minimo 8 GB)"
            else:
                whole_ok = True
        out.append({
            "path": path, "name": n["name"], "type": n["type"], "size": n["size"],
            "fstype": n["fstype"], "label": n["label"], "uuid": n["uuid"],
            "model": n["model"], "tran": n["tran"], "rm": n["rm"],
            "eligible": not reason, "reason": reason,
            "whole_ok": whole_ok, "whole_reason": whole_reason,
            "parts": [{"path": k["path"], "fstype": k["fstype"], "label": k["label"], "size": k["size"]}
                      for k in [nodes[c] for c in n["children"] if c in nodes]],
        })
    return out


def enrich_candidate(cfg, c):
    """Completa con una lettura diretta (blkid) i dati che lsblk/udev non hanno ancora."""
    pr = probe_device(c["path"])
    c = dict(c)
    if pr:
        for k in ("uuid", "fstype", "label"):
            if pr[k] and not c[k]:
                c[k] = pr[k]
    registered = {x["uuid"].lower() for x in cfg["secondaries"] if x.get("uuid")}
    if c["uuid"] and c["uuid"].lower() in registered:
        c["eligible"] = False
        c["reason"] = "gia' registrata"
    return c


def _covers(a, b):
    """True se b sta dentro a ed e' sullo stesso volume (un mount interno non conta)."""
    if not (b == a or b.startswith(a.rstrip("/") + "/")):
        return False
    try:
        return os.stat(a).st_dev == os.stat(b).st_dev
    except OSError:
        return True


def list_volumes(cfg, nodes):
    """Scansione delle unita': volumi montati (utilizzabili come primarie) e non montati."""
    skip_prefix = ("/boot", "/snap", "/var/snap", "/run", "/sys", "/proc", "/dev", MOUNT_BASE)
    prim_real = [os.path.realpath(p["path"]) for p in cfg["primaries"] if os.path.isdir(p["path"])]
    seen = set()
    out = []
    for path in sorted(nodes):
        n = nodes[path]
        if not n["fstype"] or n["fstype"] in BLOCKED_FS:
            continue
        top = sorted(n["tops"])[0] if n["tops"] else path
        base = {"source": path, "fstype": n["fstype"], "label": n["label"], "size": n["size"],
                "model": (nodes.get(top) or {}).get("model", ""), "tran": (nodes.get(top) or {}).get("tran", "")}
        mps = [m for m in n["mountpoints"] if m.startswith("/")]
        if not mps:
            if n["type"] in ("part", "disk", "lvm", "crypt"):
                out.append(dict(base, mount="", is_os=False, used=None, total=None, eligible=False,
                                reason="non montata: montala per usarla come primaria"))
            continue
        for m in mps:
            if m in seen:
                continue
            if m != "/" and any(m == p or m.startswith(p + "/") for p in skip_prefix):
                continue
            seen.add(m)
            real = os.path.realpath(m)
            reason = ""
            if any(_covers(r, real) or _covers(real, r) for r in prim_real):
                reason = "gia' configurata come primaria"
            used = total = None
            try:
                du = shutil.disk_usage(m)
                used, total = du.used, du.total
            except OSError:
                pass
            out.append(dict(base, mount=m, is_os=(m == "/"), used=used, total=total,
                            eligible=not reason, reason=reason))
    out.sort(key=lambda v: (not v["is_os"], v["mount"] == "", v["mount"] or v["source"]))
    return out


def abs_excludes(src_root):
    """Se la primaria e' la radice del sistema, esclude pseudo-filesystem e swap."""
    if src_root == "/":
        return {"/proc", "/sys", "/dev", "/run", "/tmp", "/swap.img", "/swapfile", "/lost+found", MOUNT_BASE}
    return set()


def list_mounts(nodes):
    res = []
    skip_prefix = ("/boot", "/snap", "/var/snap", "/run", "/sys", "/proc", "/dev", MOUNT_BASE)
    for n in nodes.values():
        for m in n["mountpoints"]:
            if not m.startswith("/") or m == "/":
                continue
            if any(m == p or m.startswith(p + "/") for p in skip_prefix):
                continue
            if n["fstype"]:
                res.append({"path": m, "fstype": n["fstype"], "size": n["size"], "source": n["path"]})
    return sorted(res, key=lambda x: x["path"])


def mkfs_cmd(fs, dev, label, whole_disk=False):
    if fs in ("ext2", "ext3", "ext4"):
        return ["mkfs." + fs, "-F", "-L", label, dev]
    if fs == "xfs":
        return ["mkfs.xfs", "-f", "-L", label, dev]
    if fs == "btrfs":
        return ["mkfs.btrfs", "-f", "-L", label, dev]
    if fs == "ntfs":
        return ["mkfs.ntfs", "-F", "-f", "-L", label, dev]
    if fs == "exfat":
        return ["mkfs.exfat", "-L", label, dev]
    if fs == "vfat":
        cmd = ["mkfs.vfat", "-F", "32", "-n", label]
        if whole_disk:
            cmd.append("-I")
        return cmd + [dev]
    if fs == "f2fs":
        return ["mkfs.f2fs", "-f", "-l", label, dev]
    raise UserError("Filesystem non supportato: " + fs)


# ----------------------------------------------------------------------------
# Montaggio secondarie
# ----------------------------------------------------------------------------

def _umount_retry(path, retries=5):
    err = ""
    for _ in range(retries):
        rc, _o, err = run(["umount", path], timeout=60)
        if rc == 0:
            return True, ""
        time.sleep(1.5)
    return False, err


class MountedSecondary:
    def __init__(self, sec):
        self.sec = sec
        self.mp = None
        self.we_mounted = False
        self.extra = []              # partizioni aggiuntive montate (boot, EFI) del clone avviabile

    def __enter__(self):
        nodes = get_nodes(0)
        node = resolve_node(nodes, self.sec["uuid"])
        if not node:
            raise UserError("Unita' non collegata (UUID %s)" % self.sec["uuid"])
        mps = [m for m in node["mountpoints"] if m.startswith("/")]
        stale = [m for m in mps if m == MOUNT_BASE or m.startswith(MOUNT_BASE + "/")]
        if stale and IS_ROOT:
            # residui di un ciclo interrotto (crash o blackout durante il ciclo): si smonta tutto
            for m in stale:
                rc, _o, _e = run(["umount", "-R", m], timeout=60)
                if rc != 0:
                    run(["umount", "-R", "-l", m], timeout=60)
            nodes = get_nodes(0)
            node = resolve_node(nodes, self.sec["uuid"]) or node
            mps = [m for m in node["mountpoints"] if m.startswith("/")]
        if mps:
            self.mp = mps[0]
        else:
            if not IS_ROOT:
                raise UserError("Servono i permessi di root per montare le unita'")
            mp = os.path.join(MOUNT_BASE, self.sec["id"])
            os.makedirs(mp, exist_ok=True)
            rc, out, err = run(["mount", node["path"], mp], timeout=120)
            if rc != 0:
                try:
                    os.rmdir(mp)
                except OSError:
                    pass
                raise UserError("Montaggio fallito: " + safe(err or out).strip())
            self.mp = mp
            self.we_mounted = True
        try:
            if self.sec.get("bootable"):
                self._mount_extra()
            if not os.access(self.mp, os.W_OK):
                raise UserError("L'unita' e' montata in sola lettura o senza permessi di scrittura")
        except BaseException:
            self.__exit__(None, None, None)
            raise
        return self

    def _mount_extra(self):
        for role, rel in (("boot", "boot"), ("esp", "boot/efi")):
            part = (self.sec.get("parts") or {}).get(role)
            if not part:
                continue
            node = resolve_node(get_nodes(0), part["uuid"])
            if not node:
                raise UserError("Partizione '%s' della secondaria non trovata (UUID %s)" % (role, part["uuid"]))
            if any(m.startswith("/") for m in node["mountpoints"]):
                raise UserError("La partizione '%s' della secondaria e' gia' montata altrove: smontala" % role)
            tgt = os.path.join(self.mp, rel)
            os.makedirs(tgt, exist_ok=True)
            rc, out, err = run(["mount", node["path"], tgt], timeout=120)
            if rc != 0:
                raise UserError("Montaggio della partizione '%s' fallito: %s" % (role, safe(err or out).strip()))
            self.extra.append(tgt)

    def __exit__(self, *a):
        for tgt in reversed(self.extra):
            ok, err = _umount_retry(tgt)
            if not ok:
                run(["umount", "-l", tgt], timeout=60)
                L("warning", "Smontaggio rimandato per %s: %s" % (tgt, safe(err).strip()))
        self.extra = []
        if self.we_mounted and self.mp:
            try:
                os.sync()
            except Exception:
                pass
            ok, err = _umount_retry(self.mp)
            if ok:
                try:
                    os.rmdir(self.mp)
                except OSError:
                    pass
            else:
                L("warning", "Smontaggio non riuscito per %s: %s" % (self.mp, safe(err).strip()))
            self.we_mounted = False
        return False


# ----------------------------------------------------------------------------
# Clone avviabile del disco di sistema (primaria "/")
# ----------------------------------------------------------------------------

BOOT_FS_OK = ("ext2", "ext3", "ext4", "xfs")
GUID_ESP = "C12A7328-F81F-11D2-BA4B-00A0C93B5D4E"
GUID_LINUX = "0FC63DAF-8483-4772-8E79-3D69D8477DE4"
GUID_BIOSBOOT = "21686148-6449-6E6F-744E-656564454649"
MiB = 1024 * 1024
TWO_TIB = 2 * 1024 ** 4 - MiB
PRIMARY_ROOT = "/"                                     # radice del sistema da clonare (cambia solo nei test)


def _proot(path):
    return path if PRIMARY_ROOT == "/" else os.path.join(PRIMARY_ROOT, path.lstrip("/"))


BOOT_MANAGED = ("etc/fstab", "boot/grub/grub.cfg")     # generati per il clone, non copiati
BOOT_KEEP = ("boot/grub/",)                            # gestito da grub-install: non si cancella
SKELETON = (("dev", 0o755), ("proc", 0o555), ("sys", 0o555), ("run", 0o755), ("tmp", 0o1777),
            ("mnt", 0o755), ("media", 0o755), ("boot", 0o755))
PSEUDO_FS = {"proc", "sysfs", "tmpfs", "devpts", "devtmpfs", "cgroup", "cgroup2", "overlay", "none",
             "securityfs", "debugfs", "tracefs", "configfs", "fusectl", "mqueue", "hugetlbfs", "ramfs",
             "squashfs", "efivarfs", "bpf", "pstore", "autofs", "binfmt_misc", "rpc_pipefs", "swap"}
ROLE_BY_MNT = {"/": "root", "/boot": "boot", "/boot/efi": "esp", "/efi": "esp"}


def part_path(disk, n):
    return disk + ("p" if disk[-1:].isdigit() else "") + str(n)


def _node_for_source(nodes, src):
    n = nodes.get(src)
    if n:
        return n
    if src.startswith("/dev/"):
        rs = os.path.realpath(src)
        for p, x in nodes.items():
            if os.path.realpath(p) == rs:
                return x
    return None


def _mount_source(path):
    rc, out, _ = run(["findmnt", "-n", "-o", "SOURCE", "--target", path])
    if rc == 0 and out.strip():
        return re.sub(r"\[.*\]\s*$", "", out.strip().splitlines()[0].strip())
    return ""


def _fill_uuid(node):
    if node and not node["uuid"]:
        pr = probe_device(node["path"])
        if pr and pr["uuid"]:
            node = dict(node, uuid=pr["uuid"], fstype=node["fstype"] or pr["fstype"])
    return node


def detect_boot_info():
    """Come e' avviato il server (primaria '/'). Solleva UserError se il clone avviabile non e' possibile."""
    if platform.machine() != "x86_64":
        raise UserError("Il clone avviabile e' supportato solo su PC x86_64")
    if not (os.path.isfile("/usr/sbin/update-grub") and os.path.isfile("/usr/sbin/grub-install")
            and os.path.isdir("/boot/grub")):
        raise UserError("Il sistema non usa GRUB (Debian/Ubuntu): il clone avviabile non e' supportato")
    try:
        with open("/etc/crypttab", "r", encoding="utf-8", errors="replace") as f:
            if any(l.strip() and not l.strip().startswith("#") for l in f):
                raise UserError("Il disco di sistema e' cifrato (LUKS): clone avviabile non supportato")
    except OSError:
        pass
    nodes = get_nodes(0)
    root = primary_info("/", max_age=0)
    node = _fill_uuid(_node_for_source(nodes, root["source"]))
    if not node or node["type"] != "part":
        raise UserError("Il volume di sistema non e' una partizione semplice (LVM/RAID/LUKS non supportati "
                        "per il clone avviabile)")
    if node["fstype"] not in BOOT_FS_OK:
        raise UserError("Filesystem di sistema '%s' non supportato per il clone avviabile (ammessi: %s)"
                        % (node["fstype"] or "sconosciuto", ", ".join(BOOT_FS_OK)))
    if len(node["tops"]) != 1 or not node["uuid"]:
        raise UserError("Impossibile identificare il disco di sistema")
    uefi = os.path.isdir("/sys/firmware/efi")
    info = {"uefi": uefi, "disk": next(iter(node["tops"])), "root_uuid": node["uuid"], "root_fs": node["fstype"],
            "root_size": node["size"], "boot_sep": False, "boot_uuid": "", "boot_fs": "", "boot_size": 0,
            "esp_uuid": "", "esp_size": 0}
    if os.path.ismount("/boot"):
        bn = _fill_uuid(_node_for_source(nodes, _mount_source("/boot")))
        if not bn or bn["type"] != "part" or bn["fstype"] not in BOOT_FS_OK or not bn["uuid"]:
            raise UserError("La partizione /boot non e' una partizione semplice ext/xfs: non supportata")
        info.update(boot_sep=True, boot_uuid=bn["uuid"], boot_fs=bn["fstype"], boot_size=bn["size"])
    if uefi:
        esp = None
        for mp in ("/boot/efi", "/efi"):
            if os.path.ismount(mp):
                en = _fill_uuid(_node_for_source(nodes, _mount_source(mp)))
                if en and en["fstype"] == "vfat":
                    esp = en
                    break
        if not esp:
            raise UserError("Il server e' avviato in UEFI ma la partizione EFI non risulta montata in /boot/efi")
        info.update(esp_uuid=esp["uuid"], esp_size=esp["size"])
    need = [("sfdisk", "fdisk"), ("wipefs", "util-linux"), ("blkid", "util-linux"), ("mount", "util-linux"),
            ("chroot", "coreutils"), (mkfs_cmd(info["root_fs"], "x", "x")[0], "e2fsprogs/xfsprogs")]
    if uefi:
        need.append(("mkfs.vfat", "dosfstools"))
    missing = [pkg for tool, pkg in need if not shutil.which(tool)]
    if missing:
        raise UserError("Mancano degli strumenti per il clone avviabile: installa " +
                        ", ".join(sorted(set(missing))) + " (sudo apt install ...)")
    return info


def plan_layout(info, disk_size):
    table = "gpt" if (info["uefi"] or disk_size > TWO_TIB) else "dos"
    parts = []
    if info["uefi"]:
        parts.append({"role": "esp", "size": max(512 * MiB, min(info["esp_size"], 2048 * MiB)), "fs": "vfat"})
    elif table == "gpt":
        parts.append({"role": "biosboot", "size": 1 * MiB, "fs": ""})
    if info["boot_sep"]:
        parts.append({"role": "boot", "size": max(1024 * MiB, info["boot_size"]), "fs": info["boot_fs"]})
    parts.append({"role": "root", "size": None, "fs": info["root_fs"]})
    fixed = sum(x["size"] or 0 for x in parts) + 2 * MiB
    return {"table": table, "parts": parts, "root_size": disk_size - fixed}


def sfdisk_script(layout):
    lines = ["label: " + layout["table"]]
    marked = False
    for pt in layout["parts"]:
        opts = []
        if pt["size"]:
            opts.append("size=%dMiB" % (pt["size"] // MiB))
        if layout["table"] == "gpt":
            opts.append("type=" + {"esp": GUID_ESP, "biosboot": GUID_BIOSBOOT}.get(pt["role"], GUID_LINUX))
        else:
            opts.append("type=83")
            if pt["role"] in ("boot", "root") and not marked:
                opts.append("bootable")
                marked = True
        lines.append(", ".join(opts))
    return "\n".join(lines) + "\n"


def part_labels(num):
    return {"esp": "JUSTRAIDEFI", "boot": "JRBOOT%d" % num, "root": "JUSTRAID%d" % num}


def prepare_disk(disk, layout, num):
    """Cancella il disco, crea la tabella delle partizioni e formatta. Chiamare SOLO dopo tutti i controlli."""
    nodes = get_nodes(0)
    for child in list((nodes.get(disk) or {}).get("children", [])):
        run(["wipefs", "-a", child], timeout=60)
    rc, out, err = run(["wipefs", "-a", disk], timeout=120)
    if rc != 0:
        raise UserError("wipefs fallito: " + safe(err or out).strip()[-300:])
    rc, out, err = run(["sfdisk", "--wipe", "always", "--wipe-partitions", "always", "-q", disk],
                       timeout=120, input_text=sfdisk_script(layout))
    if rc != 0:
        raise UserError("Partizionamento fallito: " + safe(err or out).strip()[-300:])
    run(["blockdev", "--rereadpt", disk], timeout=30)
    run(["udevadm", "settle", "--timeout=10"], timeout=20)
    paths = [part_path(disk, i + 1) for i in range(len(layout["parts"]))]
    tried = False
    for k in range(24):
        if all(os.path.exists(x) for x in paths):
            break
        if not tried and k >= 3:
            tried = True
            run(["partx", "-a", disk], timeout=30)
        time.sleep(0.5)
    else:
        raise UserError("Le nuove partizioni non sono comparse in /dev: riprova o riavvia il server")
    labels = part_labels(num)
    result = {}
    for i, pt in enumerate(layout["parts"]):
        role = pt["role"]
        if role == "biosboot":
            continue
        rc, out, err = run(mkfs_cmd(pt["fs"], paths[i], labels[role]), timeout=1800)
        if rc != 0:
            raise UserError("Formattazione della partizione '%s' fallita: %s" % (role, safe(err or out).strip()[-300:]))
        result[role] = {"path": paths[i], "fs": pt["fs"], "label": labels[role], "uuid": ""}
    run(["udevadm", "settle", "--timeout=10"], timeout=20)
    for role, r in result.items():
        for _ in range(14):
            pr = probe_device(r["path"])
            if pr and pr["uuid"]:
                r["uuid"] = pr["uuid"]
                break
            time.sleep(0.5)
        if not r["uuid"]:
            raise UserError("Impossibile leggere l'UUID della partizione '%s'" % role)
    return result


def _add_opt(opts, opt):
    items = [x for x in opts.split(",") if x]
    if opt.split("=")[0] not in [x.split("=")[0] for x in items]:
        items.append(opt)
    return ",".join(items)


def transform_fstab(text, clone_uuids):
    """fstab della primaria -> fstab del clone: UUID di root/boot/EFI sostituiti, swap disattivato,
    altri dischi non indispensabili (nofail) cosi' il clone non si ferma in emergenza."""
    out = []
    for line in text.splitlines():
        sline = line.strip()
        if not sline or sline.startswith("#"):
            out.append(line)
            continue
        f = sline.split()
        if len(f) < 4:
            out.append(line)
            continue
        dev, mnt, fs, opts, rest = f[0], f[1], f[2], f[3], f[4:]
        if fs == "swap":
            out.append("# JUSTRAID (swap non presente sulla copia): " + sline)
            continue
        role = ROLE_BY_MNT.get(mnt)
        if role:
            if role in clone_uuids:
                dev = "UUID=" + clone_uuids[role]
            else:
                opts = _add_opt(opts, "nofail")
        elif fs not in PSEUDO_FS and "bind" not in opts.split(","):
            opts = _add_opt(opts, "nofail")
            opts = _add_opt(opts, "x-systemd.device-timeout=10s")
        out.append(" ".join([dev, mnt, fs, opts] + rest))
    return "\n".join(out) + "\n"


def _stat_sig(path):
    try:
        st = os.stat(path)
        return "%s:%d:%d" % (path, st.st_size, st.st_mtime_ns)
    except OSError:
        return path + ":-"


def boot_fingerprint():
    items = []
    try:
        for name in sorted(os.listdir(_proot("/boot"))):
            fp = os.path.join(_proot("/boot"), name)
            if os.path.isfile(fp):
                items.append(_stat_sig(fp))
    except OSError:
        pass
    items.append(_stat_sig(_proot("/etc/default/grub")))
    for d in ("/etc/default/grub.d", "/etc/grub.d"):
        try:
            for name in sorted(os.listdir(_proot(d))):
                items.append(_stat_sig(os.path.join(_proot(d), name)))
        except OSError:
            pass
    return hashlib.sha256("\n".join(items).encode("utf-8", "replace")).hexdigest()


def grub_fingerprint():
    items = [_stat_sig(_proot("/usr/sbin/grub-install"))]
    for d in ("/usr/lib/grub/x86_64-efi", "/usr/lib/grub/i386-pc", "/usr/lib/shim",
              "/usr/lib/grub/x86_64-efi-signed"):
        items.append(_stat_sig(_proot(d)))
    return hashlib.sha256("\n".join(items).encode("utf-8", "replace")).hexdigest()


class ChrootBinds:
    SPEC = (("/dev", "dev", ["--bind"]), ("devpts", "dev/pts", ["-t", "devpts"]),
            ("proc", "proc", ["-t", "proc"]), ("sysfs", "sys", ["-t", "sysfs"]))

    def __init__(self, mp):
        self.mp = mp
        self.done = []

    def __enter__(self):
        try:
            for src, rel, opts in self.SPEC:
                tgt = os.path.join(self.mp, rel)
                os.makedirs(tgt, exist_ok=True)
                rc, out, err = run(["mount"] + opts + [src, tgt], timeout=60)
                if rc != 0:
                    raise UserError("Montaggio di %s per il chroot fallito: %s" % (rel, safe(err or out).strip()))
                self.done.append(tgt)
        except BaseException:
            self.__exit__(None, None, None)
            raise
        return self

    def __exit__(self, *a):
        for tgt in reversed(self.done):
            ok, err = _umount_retry(tgt, retries=3)
            if not ok:
                run(["umount", "-l", tgt], timeout=60)
                L("warning", "Smontaggio rimandato per %s" % tgt)
        self.done = []
        return False


def _clone_disk(sec):
    node = resolve_node(get_nodes(0), sec["uuid"])
    if not node or not node["tops"]:
        raise UserError("Disco della secondaria non trovato")
    return sorted(node["tops"])[0]


def _grub_install(mp, bi, disk_dev):
    if bi["uefi"]:
        cmd = ["chroot", mp, "/usr/sbin/grub-install", "--target=x86_64-efi", "--efi-directory=/boot/efi",
               "--removable", "--no-nvram", "--recheck"]
    else:
        cmd = ["chroot", mp, "/usr/sbin/grub-install", "--target=i386-pc", "--recheck", disk_dev]
    rc, out, err = run(cmd, timeout=600)
    if rc != 0:
        raise UserError("grub-install non riuscito: " + safe(err or out).strip()[-400:])
    if bi["uefi"]:
        if not os.path.exists(os.path.join(mp, "boot/efi/EFI/BOOT/BOOTX64.EFI")):
            raise UserError("grub-install non ha creato EFI/BOOT/BOOTX64.EFI sulla partizione EFI")
    else:
        try:
            with open(disk_dev, "rb") as f:
                if f.read(512)[510:512] != b"\x55\xaa":
                    raise UserError("Il settore di avvio del disco non e' valido dopo grub-install")
        except OSError as e:
            raise UserError("Impossibile verificare il settore di avvio: %s" % (e.strerror or e))


def _update_grub(mp, root_uuid):
    rc, out, err = run(["chroot", mp, "/usr/bin/env", "GRUB_DISABLE_OS_PROBER=true", "/usr/sbin/update-grub"],
                       timeout=600)
    if rc != 0:
        raise UserError("update-grub non riuscito: " + safe(err or out).strip()[-400:])
    cfg = os.path.join(mp, "boot/grub/grub.cfg")
    try:
        with open(cfg, "r", encoding="utf-8", errors="replace") as f:
            text = f.read()
    except OSError:
        raise UserError("grub.cfg non creato nella copia")
    if root_uuid.lower() not in text.lower():
        raise UserError("grub.cfg generato non contiene l'UUID del disco clone: avvio non sicuro")


def finalize_boot(mp, sec, bi, ctl):
    """Rende avviabile la copia gia' montata in mp (cartelle di sistema, fstab, GRUB)."""
    parts = sec.get("parts") or {}
    roles = {r: x["uuid"] for r, x in parts.items() if r in ("root", "boot", "esp") and x.get("uuid")}
    for d, mode in SKELETON:
        path = os.path.join(mp, d)
        os.makedirs(path, exist_ok=True)
        os.chmod(path, mode)
    try:
        with open(_proot("/etc/fstab"), "r", encoding="utf-8", errors="replace") as f:
            text = f.read()
    except OSError as e:
        raise UserError("Impossibile leggere /etc/fstab della primaria: %s" % (e.strerror or e))
    new = transform_fstab(text, roles)
    fst = os.path.join(mp, "etc", "fstab")
    try:
        with open(fst, "r", encoding="utf-8", errors="replace") as f:
            old = f.read()
    except OSError:
        old = None
    if old != new:
        os.makedirs(os.path.dirname(fst), exist_ok=True)
        tmp = fst + TMP_SUFFIX
        with open(tmp, "w", encoding="utf-8") as f:
            f.write(new)
        os.chmod(tmp, 0o644)
        os.replace(tmp, fst)
    ctl.check()
    st = sec.get("boot_state") or {}
    fp, gfp = boot_fingerprint(), grub_fingerprint()
    esp_ok = (not bi["uefi"]) or os.path.exists(os.path.join(mp, "boot/efi/EFI/BOOT/BOOTX64.EFI"))
    need_install = st.get("gfp") != gfp or not st.get("ok") or not esp_ok
    need_cfg = need_install or st.get("fp") != fp or not os.path.exists(os.path.join(mp, "boot/grub/grub.cfg"))
    did = []
    if need_install or need_cfg:
        for tool in ("usr/sbin/grub-install", "usr/sbin/update-grub", "usr/bin/env"):
            if not os.path.exists(os.path.join(mp, tool)):
                raise UserError("GRUB non e' ancora presente nella copia (%s): riprova al prossimo ciclo" % tool)
        disk_dev = _clone_disk(sec)
        with ChrootBinds(mp):
            if need_install:
                _grub_install(mp, bi, disk_dev)
                did.append("GRUB installato")
            ctl.check()
            _update_grub(mp, roles["root"])
            did.append("menu di avvio aggiornato")
    return {"fp": fp, "gfp": gfp, "ok": True, "ts": time.time(), "did": did}


def disk_signature(nodes, disk):
    n = nodes.get(disk) or {}
    return tuple(sorted((c, nodes[c]["uuid"], nodes[c]["fstype"], nodes[c]["label"], nodes[c]["size"])
                        for c in n.get("children", []) if c in nodes))


# ----------------------------------------------------------------------------
# Motore di sincronizzazione
# ----------------------------------------------------------------------------

JOB = {"running": False}
JOB_LOCK = threading.Lock()
RUN_LOCK = threading.Lock()


def jset(**kw):
    with JOB_LOCK:
        JOB.update(kw)


def jadd(**kw):
    with JOB_LOCK:
        for k, v in kw.items():
            JOB[k] = JOB.get(k, 0) + v


def job_snapshot():
    with JOB_LOCK:
        return dict(JOB)


class Ctl:
    def check(self):
        if JOB.get("cancel"):
            raise Cancelled()


def new_stats():
    return {"scanned": 0, "new": 0, "updated": 0, "bytes": 0, "errors": 0, "skipped": 0,
            "deleted": 0, "blocked": 0, "note": "", "conflicts": 0}


def excluded_name(name):
    return name in EXCLUDE_NAMES or name.startswith(".Trash-")


def _chown_like(src_st, dst):
    if IS_ROOT:
        try:
            os.lchown(dst, src_st.st_uid, src_st.st_gid)
        except OSError:
            pass


def copy_file(src, dst, src_st, ctl, st):
    tmp = dst + TMP_SUFFIX
    try:
        with open(src, "rb") as fi, open(tmp, "wb") as fo:
            while True:
                ctl.check()
                buf = fi.read(CHUNK)
                if not buf:
                    break
                fo.write(buf)
                st["bytes"] += len(buf)
                jadd(bytes=len(buf))
            fo.flush()
        try:
            shutil.copymode(src, tmp)
        except OSError:
            pass
        try:
            os.utime(tmp, ns=(src_st.st_atime_ns, src_st.st_mtime_ns))
        except OSError:
            pass
        _chown_like(src_st, tmp)
        os.replace(tmp, dst)
    except BaseException:
        try:
            if os.path.lexists(tmp):
                os.remove(tmp)
        except OSError:
            pass
        raise


def sync_tree(src_root, dst_root, update_modified, ctl, st, mirror=False, managed=()):
    src_root = os.path.realpath(src_root)
    excl = abs_excludes(src_root)
    if os.stat(src_root).st_dev == os.stat(dst_root).st_dev:
        raise UserError("La secondaria e' sullo stesso volume della primaria: operazione bloccata")
    logged = {"copy": 0, "err": 0}

    def note_err(msg):
        st["errors"] += 1
        jadd(errors=1)
        if logged["err"] < 100:
            L("error", msg)
        elif logged["err"] == 100:
            L("error", "Troppi errori: i successivi non vengono piu' elencati")
        logged["err"] += 1

    def conflict(msg):
        """Elemento di tipo diverso tra primaria e secondaria. Con le cancellazioni attive viene
        risolto dalla fase di cancellazione (e da una seconda passata), altrimenti e' un errore."""
        if mirror:
            st["conflicts"] += 1
            L("warning", msg)
        else:
            note_err(msg)

    def note_copy(kind, rel):
        if logged["copy"] < 300:
            L("info", "%s: %s" % (kind, rel))
        elif logged["copy"] == 300:
            L("info", "Molti file copiati: i successivi non vengono piu' elencati")
        logged["copy"] += 1

    def do_symlink(full, dst):
        try:
            if os.path.lexists(dst):
                return
            os.symlink(os.readlink(full), dst)
            st["new"] += 1
            jadd(new=1)
        except OSError as e:
            note_err("Link simbolico non copiato %s: %s" % (full, e.strerror or e))

    def on_walk_error(e):
        note_err("Impossibile leggere %s: %s" % (getattr(e, "filename", "?"), getattr(e, "strerror", e)))

    for dirpath, dirnames, filenames in os.walk(src_root, topdown=True, onerror=on_walk_error):
        ctl.check()
        rel = os.path.relpath(dirpath, src_root)
        rel = "" if rel == "." else rel
        ddir = os.path.join(dst_root, rel) if rel else dst_root
        try:
            if rel:
                if os.path.islink(ddir) or (os.path.lexists(ddir) and not os.path.isdir(ddir)):
                    raise FileExistsError("tipo diverso sulla secondaria")
                if not os.path.isdir(ddir):
                    os.makedirs(ddir, exist_ok=True)
                    try:
                        dst_st = os.stat(dirpath)
                        shutil.copymode(dirpath, ddir)
                        _chown_like(dst_st, ddir)
                    except OSError:
                        pass
            if not os.path.isdir(ddir):
                raise OSError("non e' una cartella")
        except OSError as e:
            if os.path.lexists(ddir) and (os.path.islink(ddir) or not os.path.isdir(ddir)):
                conflict("Conflitto di tipo sulla secondaria (non e' una cartella): %s" % ddir)
            else:
                note_err("Cartella non creata %s: %s" % (ddir, getattr(e, "strerror", None) or e))
            dirnames[:] = []
            continue

        keep = []
        for d in dirnames:
            full = os.path.join(dirpath, d)
            if excluded_name(d) or full in excl:
                continue
            if os.path.islink(full):
                do_symlink(full, os.path.join(ddir, d))
                continue
            if os.path.ismount(full):
                L("info", "Saltato punto di mount: %s" % full)
                continue
            keep.append(d)
        dirnames[:] = keep

        for f in filenames:
            ctl.check()
            full = os.path.join(dirpath, f)
            if excluded_name(f) or f.endswith(TMP_SUFFIX) or full in excl:
                continue
            dst = os.path.join(ddir, f)
            relf = os.path.join(rel, f) if rel else f
            if relf in managed:
                continue
            st["scanned"] += 1
            jadd(scanned=1)
            try:
                sst = os.lstat(full)
                if stat.S_ISLNK(sst.st_mode):
                    do_symlink(full, dst)
                    continue
                if not stat.S_ISREG(sst.st_mode):
                    st["skipped"] += 1
                    continue
                try:
                    dstat = os.lstat(dst)
                except FileNotFoundError:
                    dstat = None
                kind = None
                if dstat is None:
                    kind = "new"
                elif not stat.S_ISREG(dstat.st_mode):
                    conflict("Conflitto di tipo sulla secondaria (non e' un file): %s" % relf)
                    continue
                elif update_modified and (dstat.st_size != sst.st_size or sst.st_mtime - dstat.st_mtime > 2.0):
                    kind = "updated"
                if kind is None:
                    continue
                jset(file=relf)
                copy_file(full, dst, sst, ctl, st)
                st[kind] += 1
                jadd(**{kind: 1})
                note_copy("nuovo" if kind == "new" else "aggiornato", relf)
            except Cancelled:
                raise
            except OSError as e:
                if e.errno == errno.ENOSPC:
                    raise NoSpace()
                note_err("Errore su %s: %s" % (relf, e.strerror or e))
            except Exception as e:
                note_err("Errore su %s: %s" % (relf, e))
    return st


MARKER_NAME = ".justraid-unit.json"
DEL_FRACTION = 0.30
DEL_MIN = 50


def _count_items(path):
    """Numero di elementi (file, link, cartelle) in path, compreso path stesso."""
    n = 1
    for _dp, dn, fn in os.walk(path, followlinks=False):
        n += len(dn) + len(fn)
    return n


def prune_extra(src_root, dst_root, ctl, st, force=False, managed=(), keep_prefix=()):
    """Cancella dalla secondaria cio' che non esiste piu' sulla primaria.
    Opera SOLO dentro dst_root: la primaria viene soltanto interrogata (lexists)."""
    src_root = os.path.realpath(src_root)
    dst_real = os.path.realpath(dst_root)
    excl = abs_excludes(src_root)
    dst_dev = os.lstat(dst_real).st_dev

    def holds_managed(reld):
        """True se dentro reld ci sono file gestiti o prefissi da conservare (es. fstab del clone)."""
        pref = reld + "/"
        return (any(m.startswith(pref) for m in managed)
                or any(k.startswith(pref) or pref.startswith(k) for k in keep_prefix))

    def skip(note):
        st["note"] = note
        L("warning", note)

    if st["errors"]:
        return skip("Cancellazioni saltate: ci sono stati errori di lettura/copia sulla primaria")
    try:
        src_entries = [e for e in os.listdir(src_root) if not excluded_name(e)]
        dst_entries = [e for e in os.listdir(dst_real) if not excluded_name(e) and e != MARKER_NAME]
    except OSError as e:
        return skip("Cancellazioni saltate: impossibile leggere le cartelle (%s)" % (e.strerror or e))
    if not src_entries:
        if dst_entries:
            return skip("Cancellazioni saltate: la primaria risulta vuota (disco non montato?)")
        return

    extra_files, extra_dirs = [], []
    total = 0
    extra = 0
    mismatch = 0
    for dirpath, dirnames, filenames in os.walk(dst_real, topdown=True, followlinks=False):
        ctl.check()
        rel = os.path.relpath(dirpath, dst_real)
        rel = "" if rel == "." else rel
        keep = []
        for d in dirnames:
            dstp = os.path.join(dirpath, d)
            srcp = os.path.join(src_root, rel, d)
            if excluded_name(d) or srcp in excl:
                continue
            reld = os.path.join(rel, d) if rel else d
            if any((reld + "/").startswith(kp) for kp in keep_prefix):
                continue
            try:
                if os.lstat(dstp).st_dev != dst_dev:
                    continue                    # punto di mount sulla secondaria (partizione EFI/boot, bind): non si tocca
            except OSError:
                continue
            total += 1
            if os.path.islink(dstp):
                if not os.path.lexists(srcp):
                    extra_files.append(dstp)
                    extra += 1
                elif not os.path.islink(srcp):
                    extra_files.append(dstp)        # sulla primaria ora e' una cartella/file vero
                    extra += 1
                    mismatch += 1
                continue
            if os.path.ismount(srcp):
                continue                        # un altro volume montato sulla primaria: non si tocca
            if not os.path.lexists(srcp) or os.path.islink(srcp) or not os.path.isdir(srcp):
                if holds_managed(reld):
                    keep.append(d)              # non si cancella a blocco: si scende e si tolgono solo gli altri file
                    continue
                n = _count_items(dstp)
                extra_dirs.append(dstp)
                total += n - 1
                extra += n
                if os.path.lexists(srcp):
                    mismatch += 1
                continue
            keep.append(d)
        dirnames[:] = keep
        for f in filenames:
            if excluded_name(f) or (rel == "" and f == MARKER_NAME):
                continue
            relf = os.path.join(rel, f) if rel else f
            if relf in managed or any(relf.startswith(kp) for kp in keep_prefix):
                continue
            fp = os.path.join(dirpath, f)
            if f.endswith(TMP_SUFFIX):
                try:
                    os.remove(fp)               # residuo di una copia interrotta (blackout): e' nostro
                except OSError:
                    pass
                continue
            srcp = os.path.join(src_root, rel, f)
            if srcp in excl:
                continue
            total += 1
            if not os.path.lexists(srcp):
                extra_files.append(fp)
                extra += 1
            elif os.path.islink(fp) != os.path.islink(srcp) or (os.path.isdir(srcp) and not os.path.islink(srcp)):
                extra_files.append(fp)              # tipo diverso (file/link/cartella): va ricreato
                extra += 1
                mismatch += 1
    if not extra:
        return
    if not force and extra > DEL_MIN and extra > DEL_FRACTION * total:
        st["blocked"] = extra
        return skip("%d cancellazioni in sospeso bloccate dalla soglia di sicurezza (oltre il %d%% della "
                    "secondaria): se sono volute usa 'Conferma cancellazioni'" % (extra, int(DEL_FRACTION * 100)))

    logged = [0]

    def inside(path):
        parent = os.path.realpath(os.path.dirname(path))
        return parent == dst_real or parent.startswith(dst_real + os.sep)

    def remove_entry(path, is_dir):
        if not inside(path):
            st["errors"] += 1
            L("error", "Cancellazione rifiutata (fuori dalla secondaria): %s" % path)
            return
        try:
            if is_dir:
                os.rmdir(path)
            else:
                os.remove(path)
            st["deleted"] += 1
            jadd(deleted=1)
            if logged[0] < 300:
                L("info", "cancellato: %s" % os.path.relpath(path, dst_real))
            elif logged[0] == 300:
                L("info", "Molte cancellazioni: le successive non vengono piu' elencate")
            logged[0] += 1
        except OSError as e:
            st["errors"] += 1
            jadd(errors=1)
            L("error", "Cancellazione non riuscita %s: %s" % (os.path.relpath(path, dst_real), e.strerror or e))

    for fp in extra_files:
        ctl.check()
        remove_entry(fp, False)
    for dp in extra_dirs:
        for dirpath, dirnames, filenames in os.walk(dp, topdown=False, followlinks=False):
            ctl.check()
            for f in filenames:
                remove_entry(os.path.join(dirpath, f), False)
            for d in dirnames:
                full = os.path.join(dirpath, d)
                remove_entry(full, not os.path.islink(full))
        remove_entry(dp, False if os.path.islink(dp) else True)
    st["conflicts"] += mismatch


def validate_primary_runtime(path):
    if not os.path.isdir(path):
        raise UserError("La primaria non e' raggiungibile: " + path)
    if not os.access(path, os.R_OK | os.X_OK):
        raise UserError("Nessun permesso di lettura sulla primaria: " + path)


def run_cycle(trigger, force_delete=False):
    cfg = STORE.snapshot()
    secs = cfg["secondaries"]
    upd_mod = bool(cfg["settings"].get("update_modified", True))
    mirror = bool(cfg["settings"].get("mirror_deletes", True))
    with JOB_LOCK:
        JOB.clear()
        JOB.update({
            "running": True, "trigger": trigger, "started": time.time(), "finished": None,
            "total": len(secs), "index": 0, "current": "", "current_id": "", "phase": "avvio",
            "scanned": 0, "new": 0, "updated": 0, "bytes": 0, "errors": 0, "file": "", "cancel": False,
            "deleted": 0,
        })
    L("info", "Ciclo di controllo avviato (%s)" % trigger)
    started = time.time()
    results = []
    ctl = Ctl()
    if not secs:
        L("warning", "Nessuna unita' secondaria configurata: niente da fare")
    for i, sec in enumerate(secs):
        jset(index=i + 1, current=sec["name"], current_id=sec["id"], phase="preparazione", file="")
        res = {"id": sec["id"], "name": sec["name"], "status": "ok", "message": "",
               "new": 0, "updated": 0, "bytes": 0, "errors": 0, "scanned": 0, "deleted": 0, "blocked": 0,
               "free": None, "total": None, "boot": "", "boot_state": None, "boot_err": False}
        st = new_stats()
        stop = False
        try:
            if JOB.get("cancel"):
                raise Cancelled()
            prim = next((p for p in cfg["primaries"] if p["id"] == sec["primary_id"]), None)
            if not prim:
                raise UserError("Primaria associata non trovata")
            validate_primary_runtime(prim["path"])
            jset(phase="montaggio")
            with MountedSecondary(sec) as mnt:
                bootable = bool(sec.get("bootable"))
                bi = None
                if bootable:
                    try:
                        bi = detect_boot_info()
                        if bi["uefi"] != (sec.get("boot_mode") == "uefi"):
                            raise UserError("la modalita' di avvio del server e' cambiata (UEFI/BIOS): "
                                            "rimuovi e riaggiungi la secondaria")
                    except UserError as e:
                        bi = None
                        res["boot"] = "Avvio non preparato: %s" % e
                        res["boot_err"] = True
                        L("warning", "%s: %s" % (sec["name"], res["boot"]))
                managed = BOOT_MANAGED if bootable else ()
                keep_prefix = BOOT_KEEP if bootable else ()
                jset(phase="confronto e copia")
                sync_tree(prim["path"], mnt.mp, upd_mod, ctl, st, mirror, managed)
                if mirror:
                    jset(phase="cancellazioni", file="")
                    prune_extra(prim["path"], mnt.mp, ctl, st, force_delete, managed, keep_prefix)
                    if st["conflicts"]:
                        st["conflicts"] = 0
                        jset(phase="seconda passata", file="")
                        sync_tree(prim["path"], mnt.mp, upd_mod, ctl, st, mirror, managed)
                if bootable and "boot" in (sec.get("parts") or {}) and os.path.ismount("/boot"):
                    jset(phase="copia di /boot", file="")
                    bdst = os.path.join(mnt.mp, "boot")
                    sync_tree("/boot", bdst, upd_mod, ctl, st, mirror, ("grub/grub.cfg",))
                    if mirror:
                        prune_extra("/boot", bdst, ctl, st, force_delete, ("grub/grub.cfg",), ("grub/",))
                if bi:
                    jset(phase="preparazione avvio", file="")
                    try:
                        state = finalize_boot(mnt.mp, sec, bi, ctl)
                        res["boot_state"] = state
                        res["boot"] = "Avvio pronto" + ((" (" + ", ".join(state["did"]) + ")") if state["did"] else "")
                    except UserError as e:
                        res["boot"] = "Avvio non pronto: %s" % e
                        res["boot_err"] = True
                        res["boot_state"] = dict(sec.get("boot_state") or {}, ok=False)
                        L("error", "%s: %s" % (sec["name"], res["boot"]))
                jset(phase="chiusura")
                try:
                    du = shutil.disk_usage(mnt.mp)
                    res["free"], res["total"] = du.free, du.total
                except OSError:
                    pass
            msgs = []
            if st["errors"]:
                msgs.append("%d operazioni non riuscite" % st["errors"])
            if st["note"]:
                msgs.append(st["note"])
            if res["boot_err"]:
                msgs.append(res["boot"])
            if msgs:
                res["status"] = "warn"
                res["message"] = "; ".join(msgs)
        except Cancelled:
            res.update(status="annullato", message="Annullato dall'utente")
            stop = True
        except NoSpace:
            res.update(status="errore", message="Spazio esaurito sulla secondaria")
            L("error", "%s: spazio esaurito sulla secondaria" % sec["name"])
        except UserError as e:
            res.update(status="errore", message=str(e))
            L("error", "%s: %s" % (sec["name"], e))
        except Exception as e:
            res.update(status="errore", message="Errore imprevisto: %s" % e)
            L("error", "%s: errore imprevisto: %s" % (sec["name"], e))
        for k in ("new", "updated", "bytes", "errors", "scanned", "deleted", "blocked"):
            res[k] = st[k]
        results.append(res)
        L("info", "%s: %s - %d nuovi, %d aggiornati, %d cancellati, %s copiati, %d errori%s" % (
            sec["name"], res["status"], res["new"], res["updated"], res["deleted"], fmt_bytes(res["bytes"]), res["errors"],
            (" - " + res["message"]) if res["message"] else ""))
        if stop:
            break
    ok = all(r["status"] == "ok" for r in results)
    entry = {"ts": started, "duration": round(time.time() - started, 1), "trigger": trigger,
             "ok": ok, "results": results}

    def persist(d):
        d["history"].insert(0, entry)
        del d["history"][50:]
        for r in results:
            for s in d["secondaries"]:
                if s["id"] == r["id"]:
                    s["last"] = {"ts": started, "status": r["status"], "message": r["message"],
                                 "new": r["new"], "updated": r["updated"], "bytes": r["bytes"],
                                 "deleted": r["deleted"], "blocked": r["blocked"],
                                 "errors": r["errors"], "free": r["free"], "total": r["total"],
                                 "boot": r.get("boot", "")}
                    if r.get("boot_state"):
                        s["boot_state"] = r["boot_state"]
    try:
        STORE.update(persist)
    except Exception as e:
        L("error", "Salvataggio storico fallito: %s" % e)
    jset(running=False, finished=time.time(), phase="inattivo", current="", current_id="", file="")
    L("info", "Ciclo terminato in %.1f s" % entry["duration"])


def fmt_bytes(n):
    v = float(n or 0)
    for u in ("B", "KB", "MB", "GB", "TB"):
        if v < 1024 or u == "TB":
            return ("%d %s" % (v, u)) if u == "B" else ("%.1f %s" % (v, u))
        v /= 1024.0
    return "%d B" % n


def _job_main(trigger, force_delete=False):
    try:
        run_cycle(trigger, force_delete)
    except Exception as e:
        L("error", "Ciclo interrotto da errore imprevisto: %s" % e)
        jset(running=False, finished=time.time(), phase="inattivo", current="", current_id="", file="")
    finally:
        RUN_LOCK.release()


def start_job(trigger, force_delete=False):
    if not RUN_LOCK.acquire(blocking=False):
        return False
    try:
        threading.Thread(target=_job_main, args=(trigger, force_delete), daemon=True).start()
    except Exception:
        RUN_LOCK.release()
        raise
    return True


# ----------------------------------------------------------------------------
# Pianificazione
# ----------------------------------------------------------------------------

def next_run(sch, now=None):
    if not sch.get("enabled") or not sch.get("days"):
        return None
    now = now or dt.datetime.now()
    hh, mm = [int(x) for x in sch["time"].split(":")]
    for add in range(0, 9):
        day = (now + dt.timedelta(days=add)).date()
        cand = dt.datetime.combine(day, dt.time(hh, mm))
        if cand > now and cand.weekday() in sch["days"]:
            return cand
    return None


def last_due(sch, now):
    """Ultimo orario pianificato gia' trascorso (entro gli ultimi 8 giorni)."""
    hh, mm = [int(x) for x in sch["time"].split(":")]
    for back in range(0, 9):
        day = (now - dt.timedelta(days=back)).date()
        cand = dt.datetime.combine(day, dt.time(hh, mm))
        if cand <= now and cand.weekday() in sch["days"]:
            return cand
    return None


def due_action(sch, now, last_run, uptime):
    """Decide se avviare un ciclo: 'pianificato' all'ora giusta, oppure recupero se saltato."""
    if not sch.get("enabled") or not sch.get("days"):
        return None
    if now.weekday() in sch["days"] and now.strftime("%H:%M") == sch["time"]:
        return "pianificato"
    if uptime >= 120 and last_run is not None:      # attende 2 minuti dopo l'avvio (dischi e rete pronti)
        due = last_due(sch, now)
        if due is not None and last_run < due.timestamp():
            return "recupero dopo spegnimento"
    return None


def mark_scheduled(ts=None):
    STORE.update(lambda d: d.__setitem__("last_scheduled_run", ts if ts is not None else time.time()))


def scheduler_loop():
    last_key = None
    started = time.time()
    while True:
        time.sleep(10)
        try:
            sch = STORE.get("schedule")
            now = dt.datetime.now()
            action = due_action(sch, now, STORE.get("last_scheduled_run"), time.time() - started)
            if action is None:
                continue
            if action == "pianificato":
                key = now.strftime("%Y-%m-%d %H:%M")
                if key == last_key:
                    continue
                last_key = key
            if start_job(action):
                mark_scheduled()
                L("info", "Check %s partito" % action)
            elif action == "pianificato":
                L("warning", "Check pianificato rimandato: un ciclo e' gia' in corso")
        except Exception as e:
            L("error", "Errore nello scheduler: %s" % e)


# ----------------------------------------------------------------------------
# Aggiornamento automatico
# ----------------------------------------------------------------------------

UPD = {"checked": None, "status": "Mai controllato", "remote_version": None,
       "available": False, "error": None, "configured": False}
UPD_LOCK = threading.Lock()


def effective_update_url():
    return UPDATE_URL


def is_dummy_url(u):
    return (not u) or "DUMMY" in u.upper()


def http_get_text(url):
    req = urllib.request.Request(url, headers={"User-Agent": "JustRaid/" + VERSION})
    with urllib.request.urlopen(req, timeout=20) as r:
        data = r.read(2 * 1024 * 1024 + 1)
    if len(data) > 2 * 1024 * 1024:
        raise UserError("File remoto troppo grande")
    return data.decode("utf-8")


def _restart():
    try:
        L("info", "Riavvio per applicare l'aggiornamento")
        os.execv(sys.executable, [sys.executable] + sys.argv)
    except Exception as e:
        L("error", "Riavvio fallito: %s (riavvia il servizio a mano)" % e)
        try:
            RUN_LOCK.release()
        except Exception:
            pass


def _apply_update(src, rv):
    if not RUN_LOCK.acquire(blocking=False):
        raise UserError("Un ciclo di replica e' in corso: riprovo piu' tardi")
    script = os.path.abspath(__file__)
    new = script + ".new"
    try:
        with open(new, "w", encoding="utf-8") as f:
            f.write(src)
        rc, out, err = run([sys.executable, new, "--selftest"], timeout=30)
        if rc != 0 or "JUSTRAID-SELFTEST-OK" not in out:
            raise UserError("Il nuovo file non ha superato il selftest: aggiornamento annullato")
        shutil.copy2(script, script + ".bak")
        try:
            shutil.copy2(STORE.path, os.path.join(DATA_DIR, "config.json.pre-update-v" + VERSION))
        except OSError:
            pass
        try:
            shutil.copymode(script, new)
        except OSError:
            pass
        os.replace(new, script)
    except BaseException:
        RUN_LOCK.release()
        try:
            if os.path.exists(new):
                os.remove(new)
        except OSError:
            pass
        raise
    L("info", "Aggiornamento installato: %s -> %s (backup: %s.bak)" % (VERSION, rv, script))
    UPD["status"] = "Aggiornato alla %s: riavvio in corso" % rv
    threading.Timer(1.5, _restart).start()


def check_update(apply=False):
    with UPD_LOCK:
        url = effective_update_url()
        UPD["checked"] = time.time()
        if is_dummy_url(url):
            UPD.update(status="Link di aggiornamento non ancora configurato (dummy)",
                       remote_version=None, available=False, error=None, configured=False)
            return dict(UPD)
        UPD["configured"] = True
        try:
            if not url.lower().startswith("https://"):
                raise UserError("Il link deve iniziare con https://")
            src = http_get_text(url)
            m = re.search(r'^VERSION\s*=\s*"(\d+(?:\.\d+){0,3})"', src, re.M)
            if not m:
                raise UserError("Il file remoto non contiene VERSION")
            if "JUST RAID" not in src or not re.search(r"^def main\(", src, re.M):
                raise UserError("Il file remoto non sembra JUST RAID")
            try:
                compile(src, "justraid_remote.py", "exec")
            except SyntaxError as e:
                raise UserError("Il file remoto contiene errori di sintassi (riga %s)" % e.lineno)
            rv = m.group(1)
            avail = parse_version(rv) > parse_version(VERSION)
            UPD.update(remote_version=rv, available=avail, error=None,
                       status=("Disponibile la versione " + rv) if avail else ("Aggiornato (" + VERSION + ")"))
            if avail and apply:
                _apply_update(src, rv)
        except UserError as e:
            UPD.update(error=str(e), status="Errore: " + str(e))
        except (urllib.error.URLError, OSError, ValueError) as e:
            UPD.update(error=safe(e), status="Aggiornamento non raggiungibile: " + safe(e), available=False)
        return dict(UPD)


def updater_loop():
    time.sleep(90)
    while True:
        try:
            st = STORE.get("settings")
            if st["auto_update"]:
                last = UPD.get("checked") or 0
                if time.time() - last >= st["update_interval_h"] * 3600:
                    check_update(True)
        except Exception as e:
            L("error", "Errore nell'updater: %s" % e)
        time.sleep(60)


# ----------------------------------------------------------------------------
# API
# ----------------------------------------------------------------------------

PENDING = {}
PENDING_LOCK = threading.Lock()
CONFIRM_LOCK = threading.Lock()


def build_state():
    cfg = STORE.snapshot()
    nodes = {}
    lsblk_error = None
    try:
        nodes = get_nodes(8)
    except UserError as e:
        lsblk_error = str(e)
    prim_out = []
    for p in cfg["primaries"]:
        d = {"id": p["id"], "name": p["name"], "path": p["path"], "exists": os.path.isdir(p["path"]),
             "source": "", "fstype": "", "total": None, "used": None}
        if d["exists"]:
            try:
                du = shutil.disk_usage(p["path"])
                d["total"], d["used"] = du.total, du.used
            except OSError:
                pass
            try:
                info = primary_info(p["path"])
                d["source"], d["fstype"] = info["source"], info["fstype"]
            except Exception:
                pass
        prim_out.append(d)
    sec_out = []
    for s in cfg["secondaries"]:
        d = dict(s)
        node = find_node_by_uuid(nodes, s["uuid"]) if nodes else None
        d["connected"] = bool(node)
        d["device"] = node["path"] if node else ""
        mps = [m for m in node["mountpoints"] if m.startswith("/")] if node else []
        d["mounted_at"] = mps[0] if mps else ""
        if mps:
            try:
                du = shutil.disk_usage(mps[0])
                d["free"], d["total"] = du.free, du.total
            except OSError:
                pass
        sec_out.append(d)
    nr = next_run(cfg["schedule"])
    now = time.time()
    return {
        "version": VERSION,
        "now": now,
        "tz_offset": time.localtime(now).tm_gmtoff or 0,
        "hostname": socket.gethostname(),
        "is_root": IS_ROOT,
        "lsblk_error": lsblk_error,
        "data_dir": DATA_DIR,
        "cfg": {"primaries": prim_out, "secondaries": sec_out,
                "schedule": cfg["schedule"], "settings": cfg["settings"]},
        "effective_update_url": effective_update_url(),
        "next_run": ({"date": nr.strftime("%Y-%m-%d"), "time": nr.strftime("%H:%M"), "weekday": nr.weekday()}
                     if nr else None),
        "job": job_snapshot(),
        "service": service_state(),
        "update": dict(UPD),
        "history": cfg["history"][:15],
        "log": list(MEM.buf)[-150:],
    }


def api_devices(_b=None):
    cfg = STORE.snapshot()
    nodes = get_nodes(0)
    return {"devices": list_candidates(cfg, nodes), "volumes": list_volumes(cfg, nodes)}


def validate_primary_path(path):
    if not path or not os.path.isabs(path):
        raise UserError("Inserisci un percorso assoluto (es. /srv/dati)")
    path = os.path.normpath(path)
    real = os.path.realpath(path)
    if not os.path.isdir(real):
        raise UserError("La cartella non esiste: " + path)
    for bad in FORBIDDEN_PRIMARY:
        if real == bad or real.startswith(bad + "/"):
            raise UserError("Percorso non consentito come primaria: " + path)
    if DATA_DIR and (real == DATA_DIR or real.startswith(DATA_DIR + "/")):
        raise UserError("Non puoi usare la cartella dati di JUST RAID come primaria")
    if not os.access(real, os.R_OK | os.X_OK):
        raise UserError("Nessun permesso di lettura su " + path)
    return path, real


def api_primary_add(b):
    path, real = validate_primary_path(str(b.get("path", "")).strip())
    name = (str(b.get("name", "")).strip()[:40]
            or ("Sistema (SO)" if real == "/" else os.path.basename(real.rstrip("/")) or real))
    cfg = STORE.snapshot()
    for p in cfg["primaries"]:
        other = os.path.realpath(p["path"])
        if _covers(other, real) or _covers(real, other):
            raise UserError("Percorso gia' coperto dalla primaria '%s' (%s)" % (p["name"], p["path"]))
    holder = {}

    def fn(d):
        d["counters"]["p"] += 1
        pid = "p%d" % d["counters"]["p"]
        holder["p"] = {"id": pid, "name": name, "path": path, "added": time.time()}
        d["primaries"].append(holder["p"])
    STORE.update(fn)
    L("info", "Primaria aggiunta: %s (%s)" % (name, path))
    return {"primary": holder["p"]}


def ensure_default_primary():
    """Al primo avvio il volume del sistema operativo diventa la primaria predefinita."""
    d = STORE.snapshot()
    if d["primaries"] or d.get("auto_primary_done"):
        return
    try:
        get_nodes(0)
    except UserError:
        return          # senza lsblk non scelgo nulla: riprovo al prossimo avvio

    def fn(x):
        x["counters"]["p"] += 1
        x["primaries"].append({"id": "p%d" % x["counters"]["p"], "name": "Sistema (SO)", "path": "/",
                               "added": time.time(), "default_os": True})
        x["auto_primary_done"] = True
    STORE.update(fn)
    L("info", "Primaria predefinita: volume del sistema operativo (/)")


def api_primary_remove(b):
    pid = str(b.get("id", ""))
    cfg = STORE.snapshot()
    if not any(p["id"] == pid for p in cfg["primaries"]):
        raise UserError("Primaria non trovata")
    if any(s["primary_id"] == pid for s in cfg["secondaries"]):
        raise UserError("Rimuovi prima le secondarie collegate a questa primaria")
    STORE.update(lambda d: d.__setitem__("primaries", [p for p in d["primaries"] if p["id"] != pid]))
    L("info", "Primaria rimossa dalla configurazione (nessun dato toccato)")
    return {}


def api_secondary_remove(b):
    sid = str(b.get("id", ""))
    cfg = STORE.snapshot()
    sec = next((s for s in cfg["secondaries"] if s["id"] == sid), None)
    if not sec:
        raise UserError("Secondaria non trovata")
    STORE.update(lambda d: d.__setitem__("secondaries", [s for s in d["secondaries"] if s["id"] != sid]))
    L("info", "Secondaria '%s' rimossa dalla configurazione (dati sul disco intatti)" % sec["name"])
    return {}


def api_secondary_prepare(b):
    device = str(b.get("device", ""))
    pid = str(b.get("primary_id", ""))
    cfg = STORE.snapshot()
    prim = next((p for p in cfg["primaries"] if p["id"] == pid), None)
    if not prim:
        raise UserError("Seleziona una primaria valida")
    if not os.path.isdir(prim["path"]):
        raise UserError("La primaria non e' raggiungibile: " + prim["path"])
    if b.get("bootable"):
        return _prepare_bootable(cfg, prim, device)
    info = primary_info(prim["path"], max_age=0)
    fs = info["fstype"]
    if fs not in MKFS_SUPPORTED:
        raise UserError("Filesystem della primaria non gestito per la formattazione automatica: '%s'. Supportati: %s"
                        % (fs or "sconosciuto", ", ".join(sorted(MKFS_SUPPORTED))))
    nodes = get_nodes(0)
    cands = {c["path"]: c for c in list_candidates(cfg, nodes)}
    c = cands.get(device)
    if not c:
        raise UserError("Dispositivo non trovato")
    c = enrich_candidate(cfg, c)
    if not c["eligible"]:
        raise UserError("Dispositivo non selezionabile: " + c["reason"])
    adopt = bool(LABEL_RE.match(c["label"]) and c["fstype"] == fs and c["uuid"])
    if not adopt:
        binary = mkfs_cmd(fs, "x", "x")[0]
        if not shutil.which(binary):
            raise UserError("Manca %s: installa il pacchetto %s" % (binary, MKFS_SUPPORTED[fs]))
        if not shutil.which("wipefs"):
            raise UserError("Manca wipefs (pacchetto util-linux)")
    if not IS_ROOT:
        raise UserError("Servono i permessi di root: avvia JUST RAID con sudo")
    warnings = []
    try:
        du = shutil.disk_usage(prim["path"])
        if c["size"] < du.used:
            warnings.append("La secondaria (%s) e' piu' piccola dello spazio usato sul volume primario (%s)."
                            % (fmt_bytes(c["size"]), fmt_bytes(du.used)))
    except OSError:
        pass
    if not adopt and (c["fstype"] or c["label"]):
        warnings.append("Contiene gia' dati: filesystem '%s', etichetta '%s'." % (c["fstype"] or "-", c["label"] or "-"))
    token = secrets.token_urlsafe(16)
    with PENDING_LOCK:
        for k in [k for k, v in PENDING.items() if v["exp"] < time.time()]:
            PENDING.pop(k, None)
        PENDING[token] = {"device": device, "size": c["size"], "uuid": c["uuid"], "fstype": c["fstype"],
                          "label": c["label"], "primary_id": pid, "fs": fs, "adopt": adopt,
                          "exp": time.time() + 300}
    ok_boot, why_boot = _boot_option(prim, c)
    return {"token": token, "device": device, "size": c["size"], "model": c["model"], "tran": c["tran"],
            "current_fs": c["fstype"], "current_label": c["label"], "target_fs": fs, "adopt": adopt,
            "will_format": not adopt, "primary": {"id": prim["id"], "name": prim["name"], "path": prim["path"]},
            "bootable": False, "boot_option": {"available": ok_boot, "forced": False, "reason": why_boot},
            "warnings": warnings, "confirm_word": os.path.basename(device)}


def _boot_option(prim, c):
    """Il riquadro 'Includi ISO' e' disponibile? Ritorna (disponibile, motivo)."""
    if os.path.realpath(prim["path"]) != "/":
        return False, "serve come primaria il disco del sistema operativo (/)"
    if c["type"] != "disk":
        return False, "serve un disco intero, non una partizione"
    if not c["whole_ok"]:
        return False, c["whole_reason"]
    try:
        bi = detect_boot_info()
        used = shutil.disk_usage("/").used
        if plan_layout(bi, c["size"])["root_size"] < used:
            return False, "il disco e' troppo piccolo per contenere il sistema (%s)" % fmt_bytes(used)
    except UserError as e:
        return False, str(e)
    return True, ""


def _prepare_bootable(cfg, prim, device):
    if os.path.realpath(prim["path"]) != "/":
        raise UserError("Il clone avviabile richiede come primaria il volume del sistema operativo (/)")
    if not IS_ROOT:
        raise UserError("Servono i permessi di root: avvia JUST RAID con sudo")
    bi = detect_boot_info()
    nodes = get_nodes(0)
    cands = {c["path"]: c for c in list_candidates(cfg, nodes)}
    c = cands.get(device)
    if not c or c["type"] != "disk":
        raise UserError("Per il clone avviabile scegli un disco intero")
    if not c["whole_ok"]:
        raise UserError("Disco non utilizzabile: " + c["whole_reason"])
    layout = plan_layout(bi, c["size"])
    used = shutil.disk_usage("/").used
    if layout["root_size"] < used:
        raise UserError("Il disco e' troppo piccolo: servono almeno %s per i dati del sistema (disponibili %s)"
                        % (fmt_bytes(used), fmt_bytes(max(layout["root_size"], 0))))
    labels = part_labels(cfg["counters"]["s"] + 1)
    warnings = ["Verra' CANCELLATO L'INTERO DISCO %s e ripartizionato: %s." % (
        device, "UEFI (partizione EFI + sistema)" if bi["uefi"] else "BIOS tradizionale")]
    if c["parts"]:
        warnings.append("Contiene attualmente: " + "; ".join(
            "%s %s%s %s" % (os.path.basename(x["path"]), x["fstype"] or "-",
                            (" '%s'" % x["label"]) if x["label"] else "", fmt_bytes(x["size"])) for x in c["parts"]))
    warnings.append("Dopo la formattazione avvia un Check manuale per fare la prima copia: puo' richiedere molto tempo.")
    warnings.append("Il clone si avvia dal BIOS/UEFI scegliendo questo disco come dispositivo di avvio "
                    "(o automaticamente se il disco di sistema non c'e' piu').")
    token = secrets.token_urlsafe(16)
    forced = not bool(c["eligible"])
    with PENDING_LOCK:
        for k in [k for k, v in PENDING.items() if v["exp"] < time.time()]:
            PENDING.pop(k, None)
        PENDING[token] = {"device": device, "size": c["size"], "primary_id": prim["id"], "adopt": False,
                          "bootable": True, "sig": disk_signature(nodes, device), "root_uuid": bi["root_uuid"],
                          "uefi": bi["uefi"], "exp": time.time() + 300}
    return {"token": token, "device": device, "size": c["size"], "model": c["model"], "tran": c["tran"],
            "current_fs": "", "current_label": "", "target_fs": bi["root_fs"], "adopt": False, "will_format": True,
            "bootable": True, "boot_mode": "uefi" if bi["uefi"] else "bios", "table": layout["table"],
            "boot_option": {"available": True, "forced": forced, "reason": ""},
            "layout": [{"role": x["role"], "size": x["size"] if x["size"] else layout["root_size"],
                        "fs": x["fs"], "label": labels.get(x["role"], "")} for x in layout["parts"]],
            "primary": {"id": prim["id"], "name": prim["name"], "path": prim["path"]},
            "warnings": warnings, "confirm_word": os.path.basename(device)}


def _do_confirm_bootable(pend):
    cfg = STORE.snapshot()
    prim = next((x for x in cfg["primaries"] if x["id"] == pend["primary_id"]), None)
    if not prim or os.path.realpath(prim["path"]) != "/":
        raise UserError("La primaria selezionata non e' piu' il volume di sistema")
    dev = pend["device"]
    nodes = get_nodes(0)
    cands = {c["path"]: c for c in list_candidates(cfg, nodes)}
    c = cands.get(dev)
    if (not c or c["type"] != "disk" or not c["whole_ok"] or c["size"] != pend["size"]
            or disk_signature(nodes, dev) != pend["sig"]):
        raise UserError("Il disco e' cambiato dopo la selezione: ripeti l'operazione")
    bi = detect_boot_info()
    if bi["root_uuid"] != pend["root_uuid"] or bi["uefi"] != pend["uefi"]:
        raise UserError("Il sistema e' cambiato dopo la selezione: ripeti l'operazione")
    layout = plan_layout(bi, c["size"])
    num = cfg["counters"]["s"] + 1
    sid = "s%d" % num
    L("warning", "CLONE AVVIABILE: cancello e riparto l'intero disco %s (%s)" % (dev, "UEFI" if bi["uefi"] else "BIOS"))
    parts = prepare_disk(dev, layout, num)
    root = parts["root"]
    entry = {"id": sid, "name": "Secondaria %d" % num, "uuid": root["uuid"], "fstype": root["fs"],
             "label": root["label"], "primary_id": prim["id"], "size": c["size"], "model": c["model"],
             "added": time.time(), "last": None, "bootable": True, "disk": dev,
             "boot_mode": "uefi" if bi["uefi"] else "bios", "table": layout["table"],
             "parts": {r: {"uuid": x["uuid"], "path": x["path"], "fs": x["fs"]} for r, x in parts.items()},
             "boot_state": {}}
    with MountedSecondary(entry) as mnt:
        marker = os.path.join(mnt.mp, MARKER_NAME)
        try:
            with open(marker, "w", encoding="utf-8") as f:
                json.dump({"id": sid, "primary": "/", "bootable": True, "created": time.time(),
                           "by": "JUST RAID " + VERSION}, f)
        except OSError as e:
            raise UserError("Scrittura di prova fallita sulla nuova unita': %s" % (e.strerror or e))

    def fn(d):
        d["counters"]["s"] = max(d["counters"]["s"], num)
        d["secondaries"].append(entry)
    STORE.update(fn)
    L("info", "Secondaria avviabile '%s' creata su %s (%s)" % (entry["name"], dev, entry["boot_mode"].upper()))
    return {"secondary": entry, "formatted": True, "bootable": True}


def api_secondary_confirm(b):
    token = str(b.get("token", ""))
    typed = str(b.get("typed", "")).strip()
    with CONFIRM_LOCK:
        with PENDING_LOCK:
            pend = PENDING.get(token)
        if not pend or pend["exp"] < time.time():
            with PENDING_LOCK:
                PENDING.pop(token, None)
            raise UserError("Richiesta scaduta: ripeti la selezione")
        if not pend["adopt"] and typed != os.path.basename(pend["device"]):
            raise UserError("Conferma errata: scrivi esattamente '%s'" % os.path.basename(pend["device"]))
        with PENDING_LOCK:
            PENDING.pop(token, None)
        return _do_confirm(pend)


def _do_confirm(pend):
    if pend.get("bootable"):
        return _do_confirm_bootable(pend)
    cfg = STORE.snapshot()
    prim = next((p for p in cfg["primaries"] if p["id"] == pend["primary_id"]), None)
    if not prim:
        raise UserError("La primaria selezionata non esiste piu'")
    if primary_info(prim["path"], max_age=0)["fstype"] != pend["fs"]:
        raise UserError("Il filesystem della primaria e' cambiato: ripeti la selezione")
    dev = pend["device"]
    fs = pend["fs"]
    nodes = get_nodes(0)
    cands = {c["path"]: c for c in list_candidates(cfg, nodes)}
    c = cands.get(dev)
    if c:
        c = enrich_candidate(cfg, c)
    if (not c or not c["eligible"] or c["size"] != pend["size"] or c["uuid"] != pend["uuid"]
            or c["fstype"] != pend["fstype"] or c["label"] != pend["label"]):
        raise UserError("Il dispositivo e' cambiato dopo la selezione: ripeti l'operazione")
    num = cfg["counters"]["s"] + 1
    sid = "s%d" % num
    adopt = pend["adopt"]
    label = pend["label"] if adopt else "JUSTRAID%d" % num
    if not adopt:
        L("warning", "FORMATTAZIONE di %s in %s (etichetta %s)" % (dev, fs, label))
        rc, out, err = run(["wipefs", "-a", dev], timeout=120)
        if rc != 0:
            raise UserError("wipefs fallito: " + safe(err or out).strip()[-300:])
        rc, out, err = run(mkfs_cmd(fs, dev, label, whole_disk=(c["type"] == "disk")), timeout=1800)
        if rc != 0:
            raise UserError("Formattazione fallita: " + safe(err or out).strip()[-400:])
        run(["udevadm", "settle", "--timeout=10"], timeout=20)
    node = None
    for _ in range(12):
        nodes = get_nodes(0)
        n = nodes.get(dev)
        if n:
            if not (n["uuid"] and n["fstype"]):
                pr = probe_device(dev)
                if pr:
                    n = dict(n, uuid=pr["uuid"], fstype=pr["fstype"], label=pr["label"])
            if n["uuid"] and n["fstype"] == fs and (adopt or n["label"] == label):
                node = n
                break
        time.sleep(0.7)
    if not node:
        raise UserError("Impossibile leggere UUID/filesystem dopo la preparazione del disco")
    with MountedSecondary({"id": sid, "uuid": node["uuid"]}) as mnt:
        marker = os.path.join(mnt.mp, ".justraid-unit.json")
        try:
            with open(marker, "w", encoding="utf-8") as f:
                json.dump({"id": sid, "primary": prim["path"], "created": time.time(), "by": "JUST RAID " + VERSION}, f)
        except OSError as e:
            raise UserError("Scrittura di prova fallita sulla nuova unita': %s" % (e.strerror or e))
    entry = {"id": sid, "name": "Secondaria %d" % num, "uuid": node["uuid"], "fstype": fs, "label": label,
             "primary_id": prim["id"], "size": node["size"], "model": node["model"], "added": time.time(), "last": None}

    def fn(d):
        d["counters"]["s"] = max(d["counters"]["s"], num)
        d["secondaries"].append(entry)
    STORE.update(fn)
    L("info", "Secondaria '%s' aggiunta (%s, %s, primaria %s)%s" % (
        entry["name"], dev, fs, prim["name"], " - gia' inizializzata, nessuna formattazione" if adopt else ""))
    return {"secondary": entry, "formatted": not adopt}


def api_schedule(b):
    enabled = bool(b.get("enabled"))
    t = str(b.get("time", ""))
    days = b.get("days")
    fmt = str(b.get("clock_format", "24"))
    if not TIME_RE.match(t):
        raise UserError("Orario non valido")
    if not isinstance(days, list) or any((not isinstance(x, int)) or x < 0 or x > 6 for x in days):
        raise UserError("Giorni non validi")
    days = sorted(set(days))
    if enabled and not days:
        raise UserError("Seleziona almeno un giorno")
    if fmt not in ("12", "24"):
        fmt = "24"
    def fn(d):
        d["schedule"].update({"enabled": enabled, "time": t, "days": days, "clock_format": fmt})
        d["last_scheduled_run"] = time.time()       # un nuovo orario non deve far partire un "recupero"
    STORE.update(fn)
    L("info", "Pianificazione salvata: %s alle %s" % ("attiva" if enabled else "disattivata", t))
    return {}


def api_settings(b):
    try:
        interval = int(b.get("update_interval_h", 6))
    except (TypeError, ValueError):
        raise UserError("Intervallo non valido")
    if interval < 1 or interval > 168:
        raise UserError("L'intervallo deve essere tra 1 e 168 ore")
    st = {"auto_update": bool(b.get("auto_update")),
          "update_interval_h": interval, "update_modified": bool(b.get("update_modified")),
          "mirror_deletes": bool(b.get("mirror_deletes"))}
    STORE.update(lambda d: d["settings"].update(st))
    L("info", "Opzioni salvate")
    return {}


def api_check(b):
    force = bool((b or {}).get("force_delete"))
    if not start_job("manuale (cancellazioni confermate)" if force else "manuale", force):
        raise UserError("Un ciclo e' gia' in corso")
    return {"started": True}


def api_cancel(_b):
    if not JOB.get("running"):
        raise UserError("Nessun ciclo in corso")
    jset(cancel=True)
    L("warning", "Annullamento richiesto")
    return {}


def api_update_check(_b):
    return {"update": check_update(False)}


def api_update_apply(_b):
    return {"update": check_update(True)}


def api_setup(b):
    with SETUP_LOCK:
        if STORE.get("auth"):
            raise UserError("Credenziali gia' impostate")
        user = str(b.get("username", "")).strip()
        set_credentials(user, str(b.get("password", "")))
    L("info", "Credenziali iniziali impostate (utente %s)" % user)
    return {}


ROUTES = {
    "/api/setup": api_setup,
    "/api/primary/add": api_primary_add,
    "/api/primary/remove": api_primary_remove,
    "/api/secondary/prepare": api_secondary_prepare,
    "/api/secondary/confirm": api_secondary_confirm,
    "/api/secondary/remove": api_secondary_remove,
    "/api/schedule": api_schedule,
    "/api/settings": api_settings,
    "/api/check": api_check,
    "/api/cancel": api_cancel,
    "/api/update/check": api_update_check,
    "/api/update/apply": api_update_apply,
}


# ----------------------------------------------------------------------------
# Server HTTP
# ----------------------------------------------------------------------------

class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    server_version = "JustRaid"

    def log_message(self, fmt, *args):
        pass

    def _send(self, status, body, ctype="application/json; charset=utf-8", headers=None):
        if isinstance(body, (dict, list)):
            body = json.dumps(body).encode("utf-8")
        elif isinstance(body, str):
            body = body.encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Content-Security-Policy",
                         "default-src 'self'; style-src 'unsafe-inline'; script-src 'unsafe-inline'; frame-ancestors 'none'")
        for k, v in (headers or {}).items():
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(body)

    def _authorized(self):
        h = self.headers.get("Authorization", "")
        ok = False
        if h.startswith("Basic "):
            try:
                user, _, pw = base64.b64decode(h[6:]).decode("utf-8").partition(":")
                ok = check_auth(user, pw, STORE.get("auth"))
            except Exception:
                ok = False
        if not ok:
            time.sleep(1)
            self._send(401, {"ok": False, "error": "Autenticazione richiesta"},
                       headers={"WWW-Authenticate": 'Basic realm="JUST RAID", charset="UTF-8"'})
        return ok

    def do_GET(self):
        try:
            path = urlparse(self.path).path
            if not STORE.get("auth"):
                if path in ("/", "/index.html"):
                    self._send(200, SETUP_PAGE.replace("__VERSION__", VERSION), "text/html; charset=utf-8")
                else:
                    self._send(403, {"ok": False, "error": "Configurazione iniziale non completata"})
                return
            if not self._authorized():
                return
            if path in ("/", "/index.html"):
                self._send(200, PAGE.replace("__VERSION__", VERSION), "text/html; charset=utf-8")
            elif path == "/api/state":
                self._send(200, dict(build_state(), ok=True))
            elif path == "/api/devices":
                self._send(200, dict(api_devices(), ok=True))
            else:
                self._send(404, {"ok": False, "error": "Non trovato"})
        except UserError as e:
            self._send(400, {"ok": False, "error": str(e)})
        except (BrokenPipeError, ConnectionResetError):
            pass
        except Exception as e:
            L("error", "Errore GET %s: %s" % (self.path, e))
            try:
                self._send(500, {"ok": False, "error": "Errore interno: " + safe(e)})
            except Exception:
                pass

    def do_POST(self):
        try:
            length = int(self.headers.get("Content-Length") or 0)
            if length < 0 or length > 1024 * 1024:
                self.close_connection = True
                self._send(413, {"ok": False, "error": "Richiesta troppo grande"})
                return
            raw = self.rfile.read(length) if length else b""
            path = urlparse(self.path).path
            if STORE.get("auth"):
                if not self._authorized():
                    return
            elif path != "/api/setup":
                self._send(403, {"ok": False, "error": "Configurazione iniziale non completata"})
                return
            if self.headers.get("X-JustRaid") != "1":
                self._send(403, {"ok": False, "error": "Richiesta non valida"})
                return
            fn = ROUTES.get(path)
            if not fn:
                self._send(404, {"ok": False, "error": "Non trovato"})
                return
            try:
                body = json.loads(raw.decode("utf-8")) if raw else {}
            except ValueError:
                self._send(400, {"ok": False, "error": "JSON non valido"})
                return
            if not isinstance(body, dict):
                self._send(400, {"ok": False, "error": "JSON non valido"})
                return
            res = fn(body) or {}
            self._send(200, dict(res, ok=True))
        except UserError as e:
            self._send(400, {"ok": False, "error": str(e)})
        except (BrokenPipeError, ConnectionResetError):
            pass
        except Exception as e:
            L("error", "Errore POST %s: %s" % (self.path, e))
            try:
                self._send(500, {"ok": False, "error": "Errore interno: " + safe(e)})
            except Exception:
                pass


# ----------------------------------------------------------------------------
# Interfaccia web
# ----------------------------------------------------------------------------

PAGE = r"""<!doctype html>
<html lang="it">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>JUST//RAID</title>
<style>
:root{
  --void:#07060d;--panel:#0e0c1c;--panel2:#15122b;--line:#2b2650;
  --cyan:#00f0ff;--mag:#ff2a6d;--yel:#fcee0a;--green:#05ffa1;
  --txt:#d9e6ff;--dim:#7f88ab;
  --mono:ui-monospace,"Cascadia Mono","DejaVu Sans Mono",Consolas,"Courier New",monospace;
  --head:"Bahnschrift","Rajdhani","Arial Narrow","Roboto Condensed","Liberation Sans Narrow",Impact,sans-serif;
}
*{box-sizing:border-box}
[hidden]{display:none!important}
html{background:var(--void)}
body{margin:0;min-height:100vh;color:var(--txt);font:14px/1.45 var(--mono);
  background:
   radial-gradient(900px 500px at 85% -10%,rgba(255,42,109,.13),transparent 60%),
   radial-gradient(800px 500px at -10% 10%,rgba(0,240,255,.10),transparent 60%),
   linear-gradient(rgba(0,240,255,.035) 1px,transparent 1px) 0 0/40px 40px,
   linear-gradient(90deg,rgba(0,240,255,.035) 1px,transparent 1px) 0 0/40px 40px,
   var(--void);}
.scan{position:fixed;inset:0;pointer-events:none;z-index:50;
  background:repeating-linear-gradient(to bottom,rgba(0,0,0,0) 0,rgba(0,0,0,0) 2px,rgba(0,0,0,.18) 3px)}
header.top{display:flex;align-items:center;justify-content:space-between;gap:16px;flex-wrap:wrap;
  padding:18px 28px;border-bottom:1px solid var(--line)}
.logo{margin:0;font:700 38px/1 var(--head);letter-spacing:.08em}
.logo .a{color:var(--yel)} .logo .s{color:var(--mag);margin:0 2px} .logo .b{color:var(--cyan)}
.logo{animation:glitch 1.1s steps(1) 1}
@keyframes glitch{
  0%{text-shadow:3px 0 var(--mag),-3px 0 var(--cyan);transform:translateX(0)}
  15%{text-shadow:-4px 0 var(--mag),4px 0 var(--cyan);transform:translateX(3px)}
  30%{text-shadow:2px 0 var(--mag),-2px 0 var(--cyan);transform:translateX(-2px)}
  45%{text-shadow:none;transform:translateX(0)}
  60%{text-shadow:5px 0 var(--mag),-5px 0 var(--cyan);transform:translateX(-4px)}
  75%,100%{text-shadow:none;transform:translateX(0)}}
.meta{display:flex;align-items:center;gap:14px;flex-wrap:wrap;font-size:13px}
.clock{color:var(--cyan);font-size:18px;letter-spacing:.06em}
.pill{padding:2px 10px;border:1px solid var(--line);color:var(--dim);
  clip-path:polygon(0 0,calc(100% - 7px) 0,100% 7px,100% 100%,7px 100%,0 calc(100% - 7px))}
.pill.run{color:var(--void);background:var(--yel);border-color:var(--yel)}
.ver{color:var(--dim)}
.dim{color:var(--dim)} .small{font-size:12px}
#banners .ban{margin:12px 28px 0;padding:10px 14px;border-left:3px solid var(--mag);background:rgba(255,42,109,.09)}
.grid{display:grid;grid-template-columns:minmax(0,1.35fr) minmax(0,1fr);gap:22px;padding:22px 28px}
@media(max-width:980px){.grid{grid-template-columns:1fr;padding:16px}header.top{padding:14px 16px}#banners .ban{margin:10px 16px 0}.logp{margin:0 16px 24px!important}}
.col{display:flex;flex-direction:column;gap:22px;min-width:0}
.panel{position:relative;background:linear-gradient(180deg,var(--panel2),var(--panel));
  border:1px solid var(--line);border-left:3px solid var(--cyan);padding:16px 18px 18px;
  clip-path:polygon(0 0,calc(100% - 16px) 0,100% 16px,100% 100%,16px 100%,0 calc(100% - 16px))}
.panel>h2{margin:0 0 12px;font:600 20px/1.1 var(--head);letter-spacing:.05em;color:var(--cyan);display:flex;align-items:center;justify-content:space-between;gap:10px}
.panel>h2 .btn{font-size:12px}
.hero{border-left-color:var(--yel);display:grid;grid-template-columns:1fr auto;gap:20px;align-items:center}
@media(max-width:620px){.hero{grid-template-columns:1fr}}
.state{font:700 34px/1 var(--head);letter-spacing:.04em}
.state.run{color:var(--yel)} .state.idle{color:var(--green)}
.sub{margin:6px 0 12px;color:var(--dim);min-height:20px;word-break:break-all}
.meter{height:6px;background:var(--line);overflow:hidden;position:relative}
.meter i{position:absolute;inset:0;width:0;background:var(--yel)}
.meter.run i{width:35%;animation:sweep 1.2s linear infinite}
@keyframes sweep{from{left:-35%}to{left:100%}}
.stats{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:10px 16px;margin:14px 0 0}
.stats div{min-width:0}
.stats dt{color:var(--dim);font-size:12px}
.stats dd{margin:0;font:600 20px/1.2 var(--head);color:var(--txt)}
.stats dd.bad{color:var(--mag)}
.hero-r{display:flex;flex-direction:column;align-items:stretch;gap:10px;min-width:190px}
.next{color:var(--dim);font-size:12px;text-align:center}
.btn{appearance:none;border:0;cursor:pointer;font:600 14px var(--head);letter-spacing:.06em;
  padding:9px 18px;color:#000;background:var(--yel);
  clip-path:polygon(0 0,calc(100% - 10px) 0,100% 10px,100% 100%,10px 100%,0 calc(100% - 10px));
  transition:filter .12s,transform .12s}
.btn:hover:not(:disabled){filter:brightness(1.15);transform:translate(-1px,-1px)}
.btn:focus-visible,.in:focus-visible,.chip:focus-visible,select:focus-visible{outline:2px solid var(--cyan);outline-offset:2px}
.btn:disabled{opacity:.35;cursor:not-allowed}
.btn.big{font-size:20px;padding:16px 22px}
.btn.sm{padding:5px 12px;font-size:13px}
.btn.cy{background:var(--cyan)} .btn.danger{background:var(--mag);color:#fff}
.btn.ghost{background:transparent;color:var(--txt);box-shadow:inset 0 0 0 1px var(--line)}
.in,select.in{width:100%;margin:4px 0;padding:8px 10px;background:#080716;color:var(--txt);border:1px solid var(--line);font:13px var(--mono);border-radius:0}
.in:focus{border-color:var(--cyan)}
.chips{display:flex;flex-wrap:wrap;gap:6px;margin:6px 0}
.chip{background:transparent;color:var(--cyan);border:1px solid var(--line);padding:3px 9px;font:12px var(--mono);cursor:pointer}
.chip.on{background:var(--cyan);color:#000;border-color:var(--cyan)}
.card{border:1px solid var(--line);background:rgba(0,0,0,.25);padding:11px 13px;margin-top:10px;position:relative}
.card.active{border-color:var(--yel);box-shadow:0 0 14px rgba(252,238,10,.25)}
.card .row{display:flex;justify-content:space-between;align-items:flex-start;gap:10px}
.card .nm{font:600 17px var(--head);letter-spacing:.04em}
.card .pth{color:var(--cyan);word-break:break-all;font-size:13px}
.card .ln{color:var(--dim);font-size:12px;margin-top:4px;word-break:break-word}
.tag{display:inline-block;padding:0 7px;font-size:12px;border:1px solid var(--line);color:var(--dim);margin-left:6px}
.tag.ok{color:var(--green);border-color:var(--green)} .tag.bad{color:var(--mag);border-color:var(--mag)} .tag.warn{color:var(--yel);border-color:var(--yel)}
.bar{height:4px;background:var(--line);margin-top:7px}
.bar i{display:block;height:100%;background:var(--cyan)}
.link{height:3px;margin:8px 0 2px;background:repeating-linear-gradient(90deg,var(--line) 0 8px,transparent 8px 14px)}
.card.active .link{background:repeating-linear-gradient(90deg,var(--yel) 0 8px,transparent 8px 14px);background-size:14px 3px;animation:flow .5s linear infinite}
@keyframes flow{to{background-position:14px 0}}
.empty{color:var(--dim);padding:10px 0}
.x{background:none;border:0;color:var(--dim);cursor:pointer;font:20px/1 var(--mono);padding:0 4px}
.x:hover{color:var(--mag)}
.trash{background:none;border:1px solid var(--line);color:var(--dim);cursor:pointer;font:12px var(--mono);padding:2px 8px}
.trash:hover{color:var(--mag);border-color:var(--mag)}
.fld{display:flex;align-items:center;gap:10px;margin:8px 0;flex-wrap:wrap}
.fld label{color:var(--dim)}
.fld input[type=checkbox],.fld input[type=radio]{accent-color:var(--cyan);width:16px;height:16px;flex:none}
.fld input[type=checkbox]+label{flex:1 1 0;min-width:0}
.time{display:flex;align-items:center;gap:6px}
.time select{width:auto;min-width:64px;margin:0}
.big-t{font:700 26px var(--head);color:var(--yel);letter-spacing:.05em}
.hist{margin-top:8px;border-top:1px dashed var(--line);padding-top:8px}
.hist .h1{display:flex;justify-content:space-between;gap:8px}
.logp{margin:0 28px 28px}
.log{height:260px;overflow:auto;background:#05040c;border:1px solid var(--line);padding:8px 10px;font-size:12px;white-space:pre-wrap;word-break:break-word}
.log .e{color:var(--mag)} .log .w{color:var(--yel)} .log .i{color:var(--txt)} .log .t{color:var(--dim)}
.overlay{position:fixed;inset:0;background:rgba(3,2,8,.82);display:flex;align-items:center;justify-content:center;z-index:100;padding:14px}
.modal{width:min(720px,100%);max-height:92vh;overflow:auto;background:var(--panel);border:1px solid var(--cyan);box-shadow:0 0 30px rgba(0,240,255,.2)}
.modal-h{display:flex;justify-content:space-between;align-items:center;padding:12px 16px;border-bottom:1px solid var(--line);font:600 20px var(--head);color:var(--cyan);letter-spacing:.05em}
.mbody{padding:14px 16px 18px;display:flex;flex-direction:column;gap:8px}
.err{color:var(--mag);min-height:18px;word-break:break-word}
.warnbox{border-left:3px solid var(--mag);background:rgba(255,42,109,.1);padding:10px 12px}
.infobox{border-left:3px solid var(--cyan);background:rgba(0,240,255,.07);padding:10px 12px}
.drow{display:grid;grid-template-columns:24px 1.1fr .7fr 1fr 1fr;gap:8px;align-items:center;padding:7px 8px;border:1px solid var(--line);margin-top:6px;cursor:pointer;font-size:12px}
.drow:hover:not(.off){border-color:var(--cyan)} .drow.off{opacity:.45;cursor:not-allowed}
.drow .dn{color:var(--cyan)} .drow .why{grid-column:2/-1;color:var(--mag)} .drow .note{grid-column:2/-1;color:var(--dim);font-size:12px}
.isobox{border:1px dashed var(--line);padding:8px 12px;margin:6px 0}
.ln.bad{color:var(--mag)}
@media(max-width:620px){.drow{grid-template-columns:24px 1fr 1fr}}
#toasts{position:fixed;right:16px;bottom:16px;display:flex;flex-direction:column;gap:8px;z-index:200;max-width:min(420px,calc(100vw - 32px))}
.toast{padding:10px 14px;background:var(--panel2);border-left:3px solid var(--cyan);box-shadow:0 0 18px rgba(0,0,0,.6);word-break:break-word}
.toast.ok{border-color:var(--green)} .toast.err{border-color:var(--mag)}
@media(prefers-reduced-motion:reduce){*{animation:none!important;transition:none!important}}
</style>
</head>
<body>
<div class="scan" aria-hidden="true"></div>
<header class="top">
  <h1 class="logo" aria-label="JUST RAID"><span class="a">JUST</span><span class="s">//</span><span class="b">RAID</span></h1>
  <div class="meta"><span id="host" class="dim"></span><span id="clock" class="clock">--:--:--</span><span id="pill" class="pill">...</span><span class="ver">v__VERSION__</span></div>
</header>
<div id="banners"></div>
<main class="grid">
  <div class="col">
    <section class="panel hero">
      <div>
        <div class="state idle" id="state">In attesa</div>
        <div class="sub" id="substate"></div>
        <div class="meter" id="meter"><i></i></div>
        <dl class="stats">
          <div><dt>Scansionati</dt><dd id="st-scanned">0</dd></div>
          <div><dt>Nuovi</dt><dd id="st-new">0</dd></div>
          <div><dt>Aggiornati</dt><dd id="st-updated">0</dd></div>
          <div><dt>Cancellati</dt><dd id="st-deleted">0</dd></div>
          <div><dt>Copiati</dt><dd id="st-bytes">0 B</dd></div>
          <div><dt>Errori</dt><dd id="st-errors">0</dd></div>
        </dl>
      </div>
      <div class="hero-r">
        <button class="btn big" id="btn-check">Check manuale</button>
        <button class="btn ghost" id="btn-cancel" hidden>Annulla ciclo</button>
        <button class="btn danger" id="btn-force" hidden>Conferma cancellazioni in sospeso</button>
        <div class="next" id="next"></div>
      </div>
    </section>
    <section class="panel">
      <h2>Unità primarie <button class="btn sm cy" id="btn-addp">Aggiungi</button></h2>
      <div id="primaries"></div>
    </section>
    <section class="panel">
      <h2>Unità secondarie <button class="btn sm cy" id="btn-adds">Aggiungi</button></h2>
      <div id="secondaries"></div>
    </section>
  </div>
  <div class="col">
    <section class="panel"><h2>Pianificazione</h2><div id="sched"></div></section>
    <section class="panel"><h2>Opzioni</h2><div id="opts"></div></section>
    <section class="panel"><h2>Avvio automatico</h2><div id="svc"></div></section>
    <section class="panel"><h2>Aggiornamenti</h2><div id="upd"></div></section>
    <section class="panel"><h2>Ultimi cicli</h2><div id="hist"></div></section>
  </div>
</main>
<section class="panel logp"><h2>Registro</h2><div id="log" class="log"></div></section>
<div id="toasts"></div>
<noscript><div class="ban" style="margin:20px;color:#ff2a6d">Serve JavaScript per usare JUST RAID.</div></noscript>
<script>
"use strict";
var S = null, schedDraft = null, schedDirty = false, optsDirty = false;
var DAYS = ["Lun","Mar","Mer","Gio","Ven","Sab","Dom"];
function $(s, r){ return (r || document).querySelector(s); }
function pad(n){ return String(n).padStart(2, "0"); }
function h(tag, props){
  var e = document.createElement(tag), val;
  if (props) Object.keys(props).forEach(function(k){
    var v = props[k];
    if (v === false || v == null) return;
    if (k === "class") e.className = v;
    else if (k === "value") val = v;
    else if (k.slice(0,2) === "on" && typeof v === "function") e.addEventListener(k.slice(2), v);
    else e.setAttribute(k, v === true ? "" : v);
  });
  for (var i = 2; i < arguments.length; i++) add(e, arguments[i]);
  if (val !== undefined) e.value = val;
  return e;
}
function add(e, kid){
  if (kid == null || kid === false) return;
  if (Array.isArray(kid)) { kid.forEach(function(k){ add(e, k); }); return; }
  e.append(kid.nodeType ? kid : document.createTextNode(String(kid)));
}
function fmtBytes(n){
  if (n == null) return "—";
  var u = ["B","KB","MB","GB","TB"], i = 0, v = n;
  while (v >= 1024 && i < u.length - 1){ v /= 1024; i++; }
  return (i === 0 ? String(v) : v.toFixed(v >= 100 ? 0 : 1)) + " " + u[i];
}
function fmtTime(hhmm, fmt){
  var p = hhmm.split(":"), hh = Number(p[0]), mm = Number(p[1]);
  if (fmt === "12"){ var ap = hh < 12 ? "AM" : "PM"; var h12 = hh % 12 === 0 ? 12 : hh % 12; return pad(h12) + ":" + pad(mm) + " " + ap; }
  return pad(hh) + ":" + pad(mm);
}
function shifted(epoch){ return new Date((epoch + S.tz_offset) * 1000); }
function fmtStamp(epoch){
  var d = shifted(epoch), fmt = S.cfg.schedule.clock_format;
  return pad(d.getUTCDate()) + "/" + pad(d.getUTCMonth() + 1) + " " + fmtTime(pad(d.getUTCHours()) + ":" + pad(d.getUTCMinutes()), fmt);
}
function toast(msg, kind){
  var t = h("div", {class: "toast " + (kind || "")}, msg);
  $("#toasts").append(t);
  setTimeout(function(){ t.remove(); }, 6000);
}
async function api(path, body){
  var opt = body === undefined ? {} : {method: "POST", headers: {"Content-Type": "application/json", "X-JustRaid": "1"}, body: JSON.stringify(body)};
  var r = await fetch(path, opt), j;
  try { j = await r.json(); } catch (e) { throw new Error("Risposta non valida (" + r.status + ")"); }
  if (!r.ok || j.ok === false) throw new Error(j.error || ("Errore " + r.status));
  return j;
}
function modal(title, body){
  var ov = h("div", {class: "overlay"}, h("div", {class: "modal", role: "dialog", "aria-modal": "true"},
    h("div", {class: "modal-h"}, h("span", null, title), h("button", {class: "x", "aria-label": "Chiudi", onclick: function(){ ov.remove(); }}, "×")),
    body));
  ov.addEventListener("mousedown", function(e){ if (e.target === ov) ov.remove(); });
  document.body.append(ov);
  return {close: function(){ ov.remove(); }, el: ov};
}
document.addEventListener("keydown", function(e){
  if (e.key === "Escape"){ var o = document.querySelectorAll(".overlay"); if (o.length) o[o.length - 1].remove(); }
});

/* ---------- render ---------- */
var SIGS = {};
function changed(name, data){
  var sig = JSON.stringify(data);
  if (SIGS[name] === sig) return false;
  SIGS[name] = sig; return true;
}
function render(){
  renderHeader(); renderJob();
  if (changed("units", [S.cfg.primaries, S.cfg.secondaries, S.job.running, S.job.current_id, S.cfg.schedule.clock_format])) renderUnits();
  renderSchedule(); renderOpts();
  if (changed("svc", S.service)) renderService();
  if (changed("upd", [S.update, S.version, S.effective_update_url, S.cfg.schedule.clock_format])) renderUpdate();
  if (changed("hist", [S.history, S.cfg.schedule.clock_format])) renderHist();
  renderLog();
}
function renderHeader(){
  $("#host").textContent = S.hostname;
  var bn = $("#banners"); bn.replaceChildren();
  if (!S.is_root) bn.append(h("div", {class: "ban"}, "JUST RAID non è in esecuzione come root: formattazione e montaggio non funzioneranno. Riavvia con sudo."));
  if (S.lsblk_error) bn.append(h("div", {class: "ban"}, S.lsblk_error));
}
function tickClock(){
  if (!S) return;
  var now = S.now + (performance.now() - S._t0) / 1000, d = shifted(now);
  var t = pad(d.getUTCHours()) + ":" + pad(d.getUTCMinutes()), fmt = S.cfg.schedule.clock_format;
  var txt = fmtTime(t, fmt).replace(/^(\d\d:\d\d)/, "$1");
  $("#clock").textContent = txt.slice(0, 5) + ":" + pad(d.getUTCSeconds()) + txt.slice(5);
}
function renderJob(){
  var j = S.job, run = !!j.running;
  $("#state").textContent = run ? "Replica in corso" : "In attesa";
  $("#state").className = "state " + (run ? "run" : "idle");
  $("#pill").textContent = run ? "attivo" : "inattivo";
  $("#pill").className = "pill" + (run ? " run" : "");
  $("#meter").className = "meter" + (run ? " run" : "");
  var sub = "";
  if (run) sub = j.trigger + " · unità " + j.index + "/" + j.total + (j.current ? " · " + j.current : "") + " · " + j.phase + (j.file ? " · " + j.file : "");
  else if (S.history.length){ var l = S.history[0]; sub = "Ultimo ciclo " + fmtStamp(l.ts) + " (" + l.trigger + ") · " + (l.ok ? "tutto ok" : "con problemi"); }
  else sub = "Nessun ciclo eseguito finora";
  $("#substate").textContent = sub;
  $("#st-scanned").textContent = j.scanned || 0;
  $("#st-new").textContent = j.new || 0;
  $("#st-updated").textContent = j.updated || 0;
  $("#st-deleted").textContent = j.deleted || 0;
  $("#st-bytes").textContent = fmtBytes(j.bytes || 0);
  var er = $("#st-errors"); er.textContent = j.errors || 0; er.className = j.errors ? "bad" : "";
  $("#btn-check").disabled = run;
  $("#btn-cancel").hidden = !run;
  var pend = 0;
  if (!run && S.history.length) S.history[0].results.forEach(function(r){ pend += r.blocked || 0; });
  $("#btn-force").hidden = !pend; $("#btn-force").dataset.pending = String(pend);
  var nr = S.next_run;
  $("#next").textContent = nr ? "Prossimo check: " + DAYS[nr.weekday] + " " + nr.date.slice(8, 10) + "/" + nr.date.slice(5, 7) + " " + fmtTime(nr.time, S.cfg.schedule.clock_format) : "Pianificazione disattivata";
}
function renderUnits(){
  var P = $("#primaries"), X = $("#secondaries");
  P.replaceChildren(); X.replaceChildren();
  var prims = S.cfg.primaries, secs = S.cfg.secondaries;
  if (!prims.length) P.append(h("div", {class: "empty"}, "Nessuna primaria. Aggiungi la cartella o il volume da proteggere."));
  prims.forEach(function(p){
    var pct = p.total ? Math.min(100, Math.round(p.used / p.total * 100)) : null;
    P.append(h("div", {class: "card"},
      h("div", {class: "row"},
        h("div", null, h("span", {class: "nm"}, p.name), h("span", {class: "tag " + (p.exists ? "ok" : "bad")}, p.exists ? "online" : "assente"), p.path === "/" ? h("span", {class: "tag"}, "sistema operativo") : null),
        h("button", {class: "trash", onclick: function(){ removeUnit("/api/primary/remove", p.id, "Rimuovere la primaria '" + p.name + "' dalla configurazione? I dati non vengono toccati."); }}, "Rimuovi")),
      h("div", {class: "pth"}, p.path),
      h("div", {class: "ln"}, [p.source, p.fstype].filter(Boolean).join(" · ") + (p.total ? " · usato " + fmtBytes(p.used) + " di " + fmtBytes(p.total) : "")),
      pct == null ? null : h("div", {class: "bar"}, h("i", {style: "width:" + pct + "%"}))));
  });
  if (!secs.length) X.append(h("div", {class: "empty"}, prims.length ? "Nessuna secondaria. Aggiungi un disco: alla prima selezione verrà formattato (con conferma)." : "Aggiungi prima una primaria."));
  secs.forEach(function(s){
    var prim = prims.filter(function(p){ return p.id === s.primary_id; })[0];
    var active = S.job.running && S.job.current_id === s.id;
    var last = s.last ? ("Ultimo: " + fmtStamp(s.last.ts) + " · " + s.last.status + " · +" + s.last.new + " nuovi, " + s.last.updated + " aggiornati, " + fmtBytes(s.last.bytes) + (s.last.deleted ? ", " + s.last.deleted + " cancellati" : "") + (s.last.errors ? ", " + s.last.errors + " errori" : "") + (s.last.message ? " · " + s.last.message : "")) : "Mai sincronizzata";
    var space = (s.total != null && s.free != null) ? " · liberi " + fmtBytes(s.free) + " di " + fmtBytes(s.total) : (s.last && s.last.free != null ? " · liberi " + fmtBytes(s.last.free) + " di " + fmtBytes(s.last.total) + " all'ultimo ciclo" : "");
    X.append(h("div", {class: "card" + (active ? " active" : "")},
      h("div", {class: "row"},
        h("div", null, h("span", {class: "nm"}, s.name), h("span", {class: "tag " + (s.connected ? "ok" : "bad")}, s.connected ? "collegata" : "scollegata"), s.mounted_at ? h("span", {class: "tag"}, "montata") : null, s.bootable ? h("span", {class: "tag ok"}, "avviabile " + (s.boot_mode || "").toUpperCase()) : null),
        h("button", {class: "trash", onclick: function(){ removeUnit("/api/secondary/remove", s.id, "Rimuovere la secondaria '" + s.name + "' dalla configurazione? I dati sul disco restano intatti."); }}, "Rimuovi")),
      h("div", {class: "link"}),
      h("div", {class: "pth"}, (prim ? prim.name : "primaria mancante") + "  ▶  " + s.name),
      h("div", {class: "ln"}, [s.device, s.fstype, s.label, s.model].filter(Boolean).join(" · ") + (s.size ? " · " + fmtBytes(s.size) : "") + space),
      h("div", {class: "ln"}, last),
      s.bootable ? h("div", {class: "ln" + ((s.last && /non /.test(s.last.boot || "")) ? " bad" : "")}, s.last && s.last.boot ? s.last.boot : "Avvio: in attesa della prima copia") : null));
  });
}
async function removeUnit(path, id, msg){
  if (!confirm(msg)) return;
  try { await api(path, {id: id}); toast("Rimossa", "ok"); } catch (e) { toast(e.message, "err"); }
  refresh();
}
function renderSchedule(){
  if (schedDirty) return;
  if (!changed("sched", S.cfg.schedule) && schedDraft) return;
  schedDraft = JSON.parse(JSON.stringify(S.cfg.schedule));
  drawSchedule();
}
function drawSchedule(){
  var box = $("#sched"); box.replaceChildren();
  var d = schedDraft, p = d.time.split(":"), H = Number(p[0]), M = Number(p[1]), is12 = d.clock_format === "12";
  var hSel = h("select", {class: "in", "aria-label": "Ora"}), mSel = h("select", {class: "in", "aria-label": "Minuti"}), apSel = h("select", {class: "in", "aria-label": "AM/PM"}, h("option", {value: "AM"}, "AM"), h("option", {value: "PM"}, "PM"));
  var i;
  if (is12) for (i = 1; i <= 12; i++) hSel.append(h("option", {value: String(i)}, pad(i)));
  else for (i = 0; i < 24; i++) hSel.append(h("option", {value: String(i)}, pad(i)));
  for (i = 0; i < 60; i++) mSel.append(h("option", {value: String(i)}, pad(i)));
  hSel.value = String(is12 ? (H % 12 === 0 ? 12 : H % 12) : H);
  mSel.value = String(M);
  apSel.value = H < 12 ? "AM" : "PM";
  function upd(){
    var hh = Number(hSel.value), mm = Number(mSel.value);
    if (d.clock_format === "12") hh = (hh % 12) + (apSel.value === "PM" ? 12 : 0);
    d.time = pad(hh) + ":" + pad(mm); schedDirty = true;
  }
  [hSel, mSel, apSel].forEach(function(s){ s.addEventListener("change", upd); });
  var en = h("input", {type: "checkbox", id: "s-en", checked: d.enabled, onchange: function(e){ d.enabled = e.target.checked; schedDirty = true; }});
  var f24 = h("input", {type: "radio", name: "fmt", id: "f24", checked: !is12, onchange: function(){ d.clock_format = "24"; schedDirty = true; drawSchedule(); }});
  var f12 = h("input", {type: "radio", name: "fmt", id: "f12", checked: is12, onchange: function(){ d.clock_format = "12"; schedDirty = true; drawSchedule(); }});
  var chips = h("div", {class: "chips"}, DAYS.map(function(n, idx){
    var c = h("button", {class: "chip" + (d.days.indexOf(idx) >= 0 ? " on" : ""), type: "button", "aria-pressed": d.days.indexOf(idx) >= 0 ? "true" : "false", onclick: function(){
      var k = d.days.indexOf(idx); if (k >= 0) d.days.splice(k, 1); else d.days.push(idx);
      d.days.sort(); schedDirty = true; drawSchedule(); }}, n);
    return c;
  }));
  var err = h("div", {class: "err"});
  var save = h("button", {class: "btn", onclick: async function(){
    err.textContent = ""; save.disabled = true;
    try { await api("/api/schedule", {enabled: d.enabled, time: d.time, days: d.days, clock_format: d.clock_format}); schedDirty = false; toast("Pianificazione salvata", "ok"); await refresh(); }
    catch (e) { err.textContent = e.message; }
    save.disabled = false; }}, "Salva pianificazione");
  box.append(
    h("div", {class: "fld"}, en, h("label", {for: "s-en"}, "Check automatico attivo")),
    h("div", {class: "fld"}, h("label", null, "Formato orario"), f24, h("label", {for: "f24"}, "24 ore"), f12, h("label", {for: "f12"}, "12 ore")),
    h("div", {class: "fld"}, h("label", null, "Orario"), h("div", {class: "time"}, hSel, h("span", null, ":"), mSel, is12 ? apSel : null)),
    h("div", {class: "dim small"}, "Giorni della settimana"), chips, err, save);
}
function renderOpts(){
  if (optsDirty) return;
  if (!changed("opts", S.cfg.settings) && $("#opts").firstChild) return;
  var st = S.cfg.settings, box = $("#opts"); box.replaceChildren();
  var um = h("input", {type: "checkbox", id: "o-um", checked: st.update_modified, onchange: function(){ optsDirty = true; }});
  var md = h("input", {type: "checkbox", id: "o-md", checked: st.mirror_deletes, onchange: function(){ optsDirty = true; }});
  var au = h("input", {type: "checkbox", id: "o-au", checked: st.auto_update, onchange: function(){ optsDirty = true; }});
  var iv = h("input", {type: "number", class: "in", id: "o-iv", min: "1", max: "168", value: String(st.update_interval_h), oninput: function(){ optsDirty = true; }});
  var err = h("div", {class: "err"});
  var save = h("button", {class: "btn cy", onclick: async function(){
    err.textContent = ""; save.disabled = true;
    try { await api("/api/settings", {update_modified: um.checked, mirror_deletes: md.checked, auto_update: au.checked, update_interval_h: iv.value}); optsDirty = false; toast("Opzioni salvate", "ok"); await refresh(); }
    catch (e) { err.textContent = e.message; }
    save.disabled = false; }}, "Salva opzioni");
  box.append(
    h("div", {class: "fld"}, md, h("label", {for: "o-md"}, "Cancella dalla secondaria ciò che viene cancellato dalla primaria")),
    h("div", {class: "dim small"}, "Se attivo, i file e le cartelle eliminati dalla primaria vengono eliminati anche dalla secondaria; se disattivo restano sulla secondaria. La primaria non viene mai toccata. Per sicurezza non cancella nulla se la primaria risulta vuota o illeggibile, e si ferma in attesa di conferma se le cancellazioni sono troppe (oltre il 30% della secondaria)."),
    h("div", {class: "fld"}, um, h("label", {for: "o-um"}, "Aggiorna anche i file modificati sulla primaria")),
    h("div", {class: "dim small"}, "Se attivo, un file modificato sulla primaria viene riscritto anche sulla secondaria; se disattivo vengono copiati solo i file nuovi."),
    h("div", {class: "fld"}, au, h("label", {for: "o-au"}, "Aggiornamento automatico del programma")),
    h("div", {class: "fld"}, h("label", {for: "o-iv"}, "Cerca nuove versioni del programma ogni (ore)"), iv),
    err, save);
}
function renderService(){
  var v = S.service, box = $("#svc"); box.replaceChildren();
  if (v.systemd && v.installed){
    box.append(
      h("div", null, h("span", {class: "tag ok"}, "servizio attivo")),
      h("div", {class: "dim small", style: "margin-top:8px"}, "Resta acceso anche con il terminale chiuso, riparte da solo quando il server si riaccende (anche dopo un blackout) e si riavvia se si ferma. Se il check pianificato è stato saltato perché il server era spento, viene eseguito appena possibile."));
    return;
  }
  box.append(
    h("div", null, h("span", {class: "tag bad"}, v.installed ? "installato ma non in uso" : "non installato")),
    h("div", {class: "warnbox", style: "margin-top:8px"}, "In questo modo JUST RAID si ferma se chiudi il terminale e non riparte dopo un blackout."),
    h("div", {class: "dim small", style: "margin-top:8px"}, "Per renderlo sempre acceso, dal terminale del server:"),
    h("div", {class: "pth"}, "sudo python3 justraid.py --install-service"));
}
function renderUpdate(){
  var u = S.update, box = $("#upd"); box.replaceChildren();
  var err = h("div", {class: "err"});
  var chk = h("button", {class: "btn sm cy", onclick: async function(){ chk.disabled = true; try { await api("/api/update/check", {}); } catch (e) { toast(e.message, "err"); } refresh(); }}, "Cerca aggiornamenti");
  var app = h("button", {class: "btn sm", disabled: !u.available, onclick: async function(){ if (!confirm("Installare la versione " + u.remote_version + " e riavviare JUST RAID?")) return; app.disabled = true; try { await api("/api/update/apply", {}); toast("Aggiornamento in corso", "ok"); } catch (e) { toast(e.message, "err"); } refresh(); }}, "Installa ora");
  box.append(
    h("div", null, "Versione installata: ", h("b", null, S.version), u.remote_version ? "  ·  remota: " + u.remote_version : ""),
    h("div", {class: "dim small", style: "word-break:break-all"}, "Link: " + S.effective_update_url),
    h("div", {class: u.error ? "err" : "infobox", style: "margin:8px 0"}, u.status + (u.checked ? " (" + fmtStamp(u.checked) + ")" : "")),
    h("div", {class: "fld"}, chk, app));
}
function renderHist(){
  var box = $("#hist"); box.replaceChildren();
  if (!S.history.length){ box.append(h("div", {class: "empty"}, "Ancora nessun ciclo.")); return; }
  S.history.slice(0, 8).forEach(function(e){
    box.append(h("div", {class: "hist"},
      h("div", {class: "h1"}, h("span", null, fmtStamp(e.ts) + " · " + e.trigger + " · " + e.duration + " s"), h("span", {class: "tag " + (e.ok ? "ok" : "bad")}, e.ok ? "ok" : "problemi")),
      e.results.map(function(r){ return h("div", {class: "ln dim small"}, r.name + ": " + r.status + " · +" + r.new + " nuovi, " + r.updated + " agg., " + (r.deleted || 0) + " canc., " + fmtBytes(r.bytes) + (r.errors ? ", " + r.errors + " errori" : "") + (r.message ? " · " + r.message : "")); })));
  });
}
function renderLog(){
  var box = $("#log"), near = box.scrollHeight - box.scrollTop - box.clientHeight < 40;
  box.replaceChildren();
  S.log.forEach(function(l){
    var d = shifted(l.t), cls = l.l === "ERROR" ? "e" : (l.l === "WARNING" ? "w" : "i");
    box.append(h("div", null, h("span", {class: "t"}, pad(d.getUTCDate()) + "/" + pad(d.getUTCMonth() + 1) + " " + pad(d.getUTCHours()) + ":" + pad(d.getUTCMinutes()) + ":" + pad(d.getUTCSeconds()) + "  "), h("span", {class: cls}, l.m)));
  });
  if (near) box.scrollTop = box.scrollHeight;
}

/* ---------- azioni ---------- */
async function addPrimary(){
  var vols = [];
  try { vols = (await api("/api/devices")).volumes || []; } catch (e) { toast(e.message, "err"); }
  var def = null;
  vols.forEach(function(v){ if (v.is_os && v.eligible && !def) def = v; });
  var sel = def, custom = !def;
  var inp = h("input", {type: "text", class: "in", placeholder: "/srv/dati", spellcheck: "false", autocomplete: "off", disabled: !custom});
  var nm = h("input", {type: "text", class: "in", placeholder: "Nome (facoltativo)", maxlength: "40"});
  var err = h("div", {class: "err"}), M;
  var rows = vols.map(function(v){
    var use = v.total ? " · usato " + fmtBytes(v.used) + " di " + fmtBytes(v.total) : "";
    return h("label", {class: "drow" + (v.eligible ? "" : " off")},
      h("input", {type: "radio", name: "vol", disabled: !v.eligible, checked: v === def, onchange: function(){ sel = v; custom = false; inp.disabled = true; }}),
      h("span", {class: "dn"}, v.mount || v.source, v.is_os ? h("span", {class: "tag ok"}, "sistema operativo") : null),
      h("span", null, fmtBytes(v.size)),
      h("span", {class: "dim"}, [v.source, v.model].filter(Boolean).join(" · ")),
      h("span", {class: "dim"}, [v.fstype, v.label].filter(Boolean).join(" · ") + use),
      v.eligible ? null : h("span", {class: "why"}, v.reason));
  });
  var customRow = h("label", {class: "drow", style: "grid-template-columns:24px 1fr"},
    h("input", {type: "radio", name: "vol", checked: custom, onchange: function(){ custom = true; sel = null; inp.disabled = false; inp.focus(); }}),
    h("span", null, h("span", {class: "dn"}, "Cartella personalizzata"), h("span", {class: "dim"}, "  scegli tu il percorso")));
  var go = h("button", {class: "btn", onclick: async function(){
    err.textContent = "";
    var path = custom ? inp.value.trim() : (sel ? sel.mount : "");
    if (!path){ err.textContent = custom ? "Inserisci il percorso della cartella" : "Seleziona un'unità o una cartella"; return; }
    go.disabled = true;
    try { await api("/api/primary/add", {path: path, name: nm.value.trim()}); M.close(); toast("Primaria aggiunta", "ok"); refresh(); return; }
    catch (e) { err.textContent = e.message; }
    go.disabled = false; }}, "Aggiungi primaria");
  M = modal("Aggiungi unità primaria", h("div", {class: "mbody"},
    h("div", {class: "infobox"}, "Scegli il volume da replicare (il disco del sistema operativo è proposto di default) oppure una cartella. La primaria viene solo letta: non viene mai formattata, modificata o cancellata. I dischi montati dentro a un volume non sono inclusi: aggiungili come primarie a parte."),
    vols.length ? rows : h("div", {class: "dim small"}, "Nessuna unità rilevata: usa una cartella."),
    customRow, inp, nm, err, go));
}
async function addSecondary(){
  if (!S.cfg.primaries.length){ toast("Aggiungi prima una unità primaria", "err"); return; }
  var devs;
  try { devs = (await api("/api/devices")).devices; } catch (e) { toast(e.message, "err"); return; }
  var sel = null, M;
  var body = h("div", {class: "mbody"});
  var pSel = h("select", {class: "in", "aria-label": "Primaria"}, S.cfg.primaries.map(function(p){ return h("option", {value: p.id}, p.name + " — " + p.path); }));
  var err = h("div", {class: "err"});
  var list = h("div", null);
  var ROLE = {esp: "Partizione EFI", biosboot: "BIOS boot", boot: "/boot", root: "Sistema (/)"};
  function isOS(){ var p = S.cfg.primaries.filter(function(x){ return x.id === pSel.value; })[0]; return !!p && p.path === "/"; }
  function usable(d){ return d.eligible || (isOS() && d.type === "disk" && d.whole_ok); }
  var next = h("button", {class: "btn", disabled: true, onclick: async function(){
    err.textContent = ""; next.disabled = true;
    try { var plan = await api("/api/secondary/prepare", {device: sel.path, primary_id: pSel.value, bootable: !sel.eligible}); planView(plan); return; }
    catch (e) { err.textContent = e.message; }
    next.disabled = false; }}, "Avanti");
  function drawRows(){
    if (sel && !usable(sel)) sel = null;
    next.disabled = !sel;
    list.replaceChildren();
    if (!devs.length){ list.append(h("div", {class: "empty"}, "Nessun dispositivo rilevato.")); return; }
    devs.forEach(function(d){
      var ok = usable(d), whole = !d.eligible && ok, why = "";
      if (ok) why = whole ? "disco intero: verrà cancellato per creare un clone avviabile" : "";
      else why = (d.type === "disk" && d.whole_reason && isOS()) ? d.reason + " · " + d.whole_reason : d.reason;
      list.append(h("label", {class: "drow" + (ok ? "" : " off")},
        h("input", {type: "radio", name: "dev", disabled: !ok, checked: sel === d, onchange: function(){ sel = d; next.disabled = false; }}),
        h("span", {class: "dn"}, d.path), h("span", null, fmtBytes(d.size)),
        h("span", {class: "dim"}, [d.model, d.tran].filter(Boolean).join(" ") || "-"),
        h("span", {class: "dim"}, [d.fstype, d.label].filter(Boolean).join(" · ") || "vuoto"),
        why ? h("span", {class: ok ? "note" : "why"}, why) : null));
    });
  }
  pSel.addEventListener("change", drawRows);
  drawRows();
  function planView(plan){
    var typed = h("input", {type: "text", class: "in", placeholder: plan.confirm_word, autocomplete: "off", spellcheck: "false"});
    var perr = h("div", {class: "err"});
    var isBoot = !!plan.bootable, bo = plan.boot_option || {available: false, forced: false, reason: ""};
    var label = plan.will_format ? (isBoot ? "Cancella il disco e crea il clone" : "Formatta e aggiungi") : "Aggiungi";
    var go = h("button", {class: "btn " + (plan.will_format ? "danger" : ""), disabled: plan.will_format, onclick: async function(){
      perr.textContent = ""; go.disabled = true; typed.disabled = true;
      go.textContent = plan.will_format ? "Formattazione in corso..." : "Registrazione...";
      try { var r = await api("/api/secondary/confirm", {token: plan.token, typed: typed.value}); M.close(); toast(r.bootable ? "Disco preparato: avvia un Check manuale per la prima copia" : (r.formatted ? "Unità formattata e aggiunta" : "Unità aggiunta"), "ok"); refresh(); return; }
      catch (e) { perr.textContent = e.message; }
      go.textContent = label; typed.disabled = false; go.disabled = plan.will_format && typed.value.trim() !== plan.confirm_word; }}, label);
    typed.addEventListener("input", function(){ go.disabled = typed.value.trim() !== plan.confirm_word; });
    var back = h("button", {class: "btn ghost", onclick: function(){ body.replaceChildren(step1); }}, "Indietro");
    var iso = h("input", {type: "checkbox", id: "iso", checked: isBoot, disabled: !bo.available || bo.forced, onchange: async function(){
      perr.textContent = ""; iso.disabled = true;
      try { var p2 = await api("/api/secondary/prepare", {device: plan.device, primary_id: plan.primary.id, bootable: iso.checked}); planView(p2); return; }
      catch (e) { perr.textContent = e.message; iso.checked = !iso.checked; }
      iso.disabled = false; }});
    var isoBox = h("div", {class: "isobox"},
      h("div", {class: "fld"}, iso, h("label", {for: "iso"}, "Includi ISO")),
      h("div", {class: "dim small"}, (bo.available || isBoot)
        ? "Copia anche il sistema operativo e il bootloader della primaria, con le stesse impostazioni, così il server può avviarsi da questa unità. Non scarica nulla: usa il sistema già installato." + (bo.forced ? " (Obbligatorio: il disco contiene partizioni.)" : "")
        : "Non disponibile per questa unità: " + bo.reason));
    var info;
    if (isBoot) info = h("div", {class: "infobox"}, h("b", null, "Clone avviabile di '" + plan.primary.name + "' su " + plan.device + " (" + plan.boot_mode.toUpperCase() + ")"),
      plan.layout.map(function(x){ return h("div", {class: "dim small"}, (ROLE[x.role] || x.role) + " · " + fmtBytes(x.size) + (x.fs ? " · " + x.fs : "") + (x.label ? " · " + x.label : "")); }));
    else if (plan.will_format) info = h("div", {class: "warnbox"}, h("b", null, "Attenzione: " + plan.device + " verrà FORMATTATO in " + plan.target_fs + "."), h("div", null, "Tutti i dati presenti (" + fmtBytes(plan.size) + (plan.model ? ", " + plan.model : "") + ") andranno persi. Sarà la primaria '" + plan.primary.name + "' a essere replicata qui."));
    else info = h("div", {class: "infobox"}, plan.device + " è già un'unità JUST RAID (" + plan.target_fs + ", etichetta " + plan.current_label + "): verrà solo registrata, senza formattare.");
    body.replaceChildren();
    add(body, [info, isoBox,
      plan.warnings.map(function(w){ return h("div", {class: "warnbox"}, w); }),
      plan.will_format ? h("div", {class: "dim small"}, "Per confermare scrivi esattamente: " + plan.confirm_word) : null,
      plan.will_format ? typed : null, perr, h("div", {class: "fld"}, back, go)]);
  }
  var step1 = h("div", {style: "display:flex;flex-direction:column;gap:8px"},
    h("div", {class: "infobox"}, "Scegli la partizione o il disco da usare. Alla prima selezione verrà formattato con lo stesso filesystem della primaria (con conferma). Se la primaria è il disco di sistema potrai includere anche il sistema avviabile."),
    h("div", {class: "dim small"}, "Replica della primaria:"), pSel, list, err, next);
  body.append(step1);
  M = modal("Aggiungi unità secondaria", body);
}

async function refresh(){
  try {
    S = await api("/api/state"); S._t0 = performance.now();
    render(); tickClock();
  } catch (e) {
    $("#pill").textContent = "connessione persa"; $("#pill").className = "pill";
  }
}
async function loop(){
  await refresh();
  setTimeout(loop, S && S.job && S.job.running ? 1500 : 4000);
}
$("#btn-check").addEventListener("click", async function(){
  try { await api("/api/check", {}); toast("Check avviato", "ok"); } catch (e) { toast(e.message, "err"); }
  refresh();
});
$("#btn-cancel").addEventListener("click", async function(){
  try { await api("/api/cancel", {}); toast("Annullamento richiesto", "ok"); } catch (e) { toast(e.message, "err"); }
  refresh();
});
$("#btn-force").addEventListener("click", async function(){
  var n = $("#btn-force").dataset.pending || "0";
  if (!confirm("Ci sono " + n + " cancellazioni in sospeso, bloccate dalla soglia di sicurezza.\nSe sono volute (hai davvero eliminato quei file dalla primaria), verranno cancellate anche dalla secondaria. Procedere?")) return;
  try { await api("/api/check", {force_delete: true}); toast("Check con cancellazioni avviato", "ok"); } catch (e) { toast(e.message, "err"); }
  refresh();
});
$("#btn-addp").addEventListener("click", addPrimary);
$("#btn-adds").addEventListener("click", addSecondary);
setInterval(tickClock, 1000);
loop();
</script>
</body>
</html>
"""


SETUP_PAGE = r"""<!doctype html>
<html lang="it"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>JUST//RAID - prima configurazione</title>
<style>
*{box-sizing:border-box}
body{margin:0;min-height:100vh;display:flex;align-items:center;justify-content:center;padding:16px;color:#d9e6ff;
  font:14px/1.45 ui-monospace,"Cascadia Mono","DejaVu Sans Mono",Consolas,monospace;
  background:radial-gradient(800px 500px at 90% -10%,rgba(255,42,109,.16),transparent 60%),
  radial-gradient(800px 500px at -10% 10%,rgba(0,240,255,.12),transparent 60%),#07060d}
.box{width:min(460px,100%);background:#0e0c1c;border:1px solid #2b2650;border-left:3px solid #fcee0a;padding:22px 22px 24px;
  clip-path:polygon(0 0,calc(100% - 16px) 0,100% 16px,100% 100%,16px 100%,0 calc(100% - 16px))}
h1{margin:0 0 4px;font:700 34px/1 "Bahnschrift","Arial Narrow","Liberation Sans Narrow",Impact,sans-serif;letter-spacing:.08em}
h1 .a{color:#fcee0a}h1 .s{color:#ff2a6d}h1 .b{color:#00f0ff}
p{color:#7f88ab;margin:6px 0 14px}
label{display:block;margin:10px 0 2px;color:#7f88ab;font-size:12px}
input{width:100%;padding:9px 10px;background:#080716;color:#d9e6ff;border:1px solid #2b2650;font:14px ui-monospace,monospace;border-radius:0}
input:focus{outline:2px solid #00f0ff;outline-offset:1px}
button{margin-top:16px;width:100%;border:0;cursor:pointer;padding:12px;background:#fcee0a;color:#000;font:700 17px "Bahnschrift","Arial Narrow",sans-serif;letter-spacing:.06em;
  clip-path:polygon(0 0,calc(100% - 10px) 0,100% 10px,100% 100%,10px 100%,0 calc(100% - 10px))}
button:disabled{opacity:.4;cursor:wait}
.err{color:#ff2a6d;min-height:20px;margin-top:10px;word-break:break-word}
.ok{color:#05ffa1}
</style></head><body>
<div class="box">
<h1><span class="a">JUST</span><span class="s">//</span><span class="b">RAID</span></h1>
<p>Prima configurazione: scegli nome utente e password per entrare nell'interfaccia. Verranno richieste a ogni accesso.</p>
<label for="u">Nome utente (3-32 caratteri: lettere, numeri, . _ -)</label><input id="u" autocomplete="username" spellcheck="false">
<label for="p1">Password (minimo 8 caratteri)</label><input id="p1" type="password" autocomplete="new-password">
<label for="p2">Ripeti la password</label><input id="p2" type="password" autocomplete="new-password">
<div class="err" id="err"></div>
<button id="go">Salva e continua</button>
</div>
<script>
"use strict";
var go = document.getElementById("go"), err = document.getElementById("err");
async function save(){
  err.className = "err"; err.textContent = "";
  var u = document.getElementById("u").value.trim(), p1 = document.getElementById("p1").value, p2 = document.getElementById("p2").value;
  if (p1 !== p2){ err.textContent = "Le password non coincidono"; return; }
  go.disabled = true;
  try {
    var r = await fetch("/api/setup", {method: "POST", headers: {"Content-Type": "application/json", "X-JustRaid": "1"}, body: JSON.stringify({username: u, password: p1})});
    var j = await r.json();
    if (!r.ok || j.ok === false) throw new Error(j.error || ("Errore " + r.status));
    err.className = "err ok"; err.textContent = "Salvato. Ora accedi con le credenziali scelte...";
    setTimeout(function(){ location.href = "/"; }, 900);
    return;
  } catch (e) { err.textContent = e.message; }
  go.disabled = false;
}
go.addEventListener("click", save);
document.addEventListener("keydown", function(e){ if (e.key === "Enter" && !go.disabled) save(); });
</script></body></html>
"""


# ----------------------------------------------------------------------------
# Avvio
# ----------------------------------------------------------------------------

def main():
    global DATA_DIR, STORE, MEM
    ap = argparse.ArgumentParser(description="JUST RAID - replica primaria -> secondarie con interfaccia web")
    ap.add_argument("--host", default="0.0.0.0", help="indirizzo di ascolto (default 0.0.0.0)")
    ap.add_argument("--port", type=int, default=8480, help="porta (default 8480)")
    ap.add_argument("--data-dir", default=None, help="cartella dati (default /var/lib/justraid come root)")
    ap.add_argument("--reset-credentials", "--reset-password", dest="reset_credentials", action="store_true",
                    help="scegli di nuovo nome utente e password (da terminale) ed esci")
    ap.add_argument("--install-service", action="store_true",
                    help="installa il servizio di sistema: sempre acceso e avvio automatico all'accensione")
    ap.add_argument("--uninstall-service", action="store_true", help="rimuove il servizio di sistema")
    ap.add_argument("--selftest", action="store_true", help=argparse.SUPPRESS)
    args = ap.parse_args()

    if args.selftest:
        print("JUSTRAID-SELFTEST-OK " + VERSION)
        return 0

    default_dir = "/var/lib/justraid" if IS_ROOT else os.path.join(os.path.expanduser("~"), ".justraid")
    DATA_DIR = os.path.realpath(args.data_dir or default_dir)
    os.makedirs(DATA_DIR, mode=0o700, exist_ok=True)

    log.setLevel(logging.INFO)
    fh = logging.handlers.RotatingFileHandler(os.path.join(DATA_DIR, "justraid.log"),
                                              maxBytes=2 * 1024 * 1024, backupCount=3, encoding="utf-8")
    fh.setFormatter(logging.Formatter("%(asctime)s %(levelname)s %(message)s"))
    log.addHandler(fh)
    MEM = MemHandler()
    log.addHandler(MEM)

    cfg_path = os.path.join(DATA_DIR, "config.json")
    existed = os.path.exists(cfg_path)
    STORE = Store(cfg_path)
    startup_config_check(existed, cfg_path)

    if args.reset_credentials:
        if not sys.stdin.isatty():
            print("Per cambiare utente e password serve un terminale interattivo.")
            return 1
        prompt_credentials()
        if os.path.exists(SERVICE_PATH) and service_active():
            rc, _o, err = run(["systemctl", "restart", SERVICE_NAME], timeout=60)
            print("Servizio riavviato con le nuove credenziali." if rc == 0
                  else "Riavvia il servizio per applicarle: sudo systemctl restart " + SERVICE_NAME + " (" + safe(err).strip() + ")")
        else:
            print("Credenziali aggiornate. Se JUST RAID e' gia' in esecuzione, riavvialo.")
        return 0
    if args.uninstall_service:
        try:
            uninstall_service()
        except UserError as e:
            print("ERRORE: " + str(e))
            return 1
        print("Servizio rimosso: JUST RAID non parte piu' da solo.")
        return 0
    if args.install_service:
        if not STORE.get("auth") and sys.stdin.isatty():
            prompt_credentials()
        try:
            install_service(args.host, args.port, DATA_DIR)
        except UserError as e:
            print("ERRORE: " + str(e))
            return 1
        print("Servizio installato e avviato: resta acceso anche con il terminale chiuso e riparte da solo")
        print("quando il server si riaccende. Interfaccia: http://%s:%d" % (guess_ip(), args.port))
        return 0
    if not STORE.get("auth"):
        if sys.stdin.isatty():
            prompt_credentials()
        else:
            print("Prima configurazione: apri l'interfaccia dal browser per scegliere nome utente e password.")
    under_systemd = bool(os.environ.get("INVOCATION_ID"))
    if not under_systemd and os.path.exists(SERVICE_PATH) and service_active():
        print("JUST RAID e' gia' in esecuzione come servizio: http://%s:%d" % (guess_ip(), args.port))
        print("Comandi utili: sudo systemctl status %s | sudo systemctl restart %s" % (SERVICE_NAME, SERVICE_NAME))
        return 0
    if (sys.stdin.isatty() and not under_systemd and not os.path.exists(SERVICE_PATH)
            and not STORE.get("service")["declined"]):
        try:
            ans = input("\nVuoi che JUST RAID resti sempre acceso e parta da solo quando accendi il server\n"
                        "(anche dopo un blackout e con il terminale chiuso)? [S/n]: ").strip().lower()
        except (EOFError, KeyboardInterrupt):
            ans = "n"
        if ans in ("n", "no"):
            STORE.update(lambda d: d["service"].update({"declined": True}))
            print("Va bene. Potrai farlo in seguito con: sudo python3 justraid.py --install-service")
        else:
            try:
                install_service(args.host, args.port, DATA_DIR)
                print("\nFatto: JUST RAID e' ora un servizio. Resta acceso anche con il terminale chiuso e")
                print("riparte da solo all'accensione. Interfaccia: http://%s:%d" % (guess_ip(), args.port))
                return 0
            except UserError as e:
                print("\nServizio non installato: " + str(e))
                print("Riprova in seguito con: sudo python3 justraid.py --install-service")
                print("Per ora JUST RAID parte solo in questo terminale.\n")

    if not IS_ROOT:
        print("ATTENZIONE: non sei root. Formattazione e montaggio delle secondarie non funzioneranno (usa sudo).")

    try:
        ensure_default_primary()
    except Exception as e:
        L("error", "Primaria predefinita non impostata: %s" % e)
    if STORE.get("last_scheduled_run") is None:
        mark_scheduled()
    L("info", "JUST RAID %s avviato (dati in %s)" % (VERSION, DATA_DIR))
    threading.Thread(target=scheduler_loop, daemon=True).start()
    threading.Thread(target=updater_loop, daemon=True).start()

    try:
        httpd = ThreadingHTTPServer((args.host, args.port), Handler)
    except OSError as e:
        print("Impossibile aprire %s:%d - %s" % (args.host, args.port, e.strerror or e))
        return 1
    print("Interfaccia: http://%s:%d" % (guess_ip(), args.port))
    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        print("\nArresto.")
    finally:
        httpd.server_close()
    return 0


if __name__ == "__main__":
    sys.exit(main())
