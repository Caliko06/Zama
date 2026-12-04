#!/usr/bin/env python3
"""fastblast.py: sweep any families.py generator in parallel via direct `lean -j 1 -M 4500` (Air or Mini,
0 MB lake, shared .olean inodes) + fastpr.open_pr() + REST open-PR filter (avoids GitHub's 30/min GraphQL search cap).

Usage:
  python3 pipeline/fastblast.py <family_name> [--limit 60] [--workers 6] [--where air|mini] [--order pts|asc|desc] [--dry-run]
"""
import argparse, json, os, re, subprocess, sys, tempfile, threading, time, urllib.request
from concurrent.futures import ThreadPoolExecutor, as_completed

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import families, fastpr

AIRH = os.environ.get("PNP_AIR_HOST", "air")  # ssh host or ~/.ssh/config alias of the second Mac
AIRK = ["-o", "BatchMode=yes", "-o", "ConnectTimeout=8", "-o", "ControlMaster=auto",
        "-o", "ControlPath=/tmp/pnp_air_mux_%C", "-o", "ControlPersist=600", "-i", os.path.expanduser("~/.ssh/id_air")]
SLOT = os.path.expanduser("~/pnp-slots/s3/lean")
LEAN_MEM_MB = int(os.environ.get("LLM_LEAN_MEM_MB", "4500"))
_env_lock = threading.Lock()
_env_cache = {}


def desk_get(path):
    req = urllib.request.Request(f"https://pequalnp.com/desk/{path.lstrip('/')}", headers={"User-Agent": "curl/8.7.1"})
    return json.loads(urllib.request.urlopen(req, timeout=20).read())


def snapshot_open_prs(max_pages=6):
    """Fetch open PR titles via REST (5000 req/h vs GraphQL search's 30 req/min)."""
    titles = set()
    for pg in range(1, max_pages + 1):
        st, arr = fastpr.api("GET", f"repos/{fastpr.UP}/pulls?state=open&per_page=100&page={pg}")
        if st != 200 or not isinstance(arr, list):
            break
        for pr in arr:
            titles.add(pr["title"])
        if len(arr) < 100:
            break
    return titles


def get_lean_env(where):
    if where in _env_cache:
        return _env_cache[where]
    with _env_lock:
        if where in _env_cache:
            return _env_cache[where]
        if where == "air":
            cmd = 'cd ~/pnp-cal/lean && PATH="$HOME/.elan/bin:$PATH" sh -c \'echo "$(lake env which lean)"; lake env printenv LEAN_PATH\''
            p = subprocess.run(["ssh", *AIRK, AIRH, cmd], capture_output=True, text=True, timeout=30)
            lines = [l.strip() for l in p.stdout.splitlines() if l.strip()]
            if p.returncode != 0 or len(lines) < 2:
                raise RuntimeError(f"Air lean env probe failed: {p.stderr[:120]}")
            _env_cache[where] = (lines[0], lines[1])
        else:
            lb = subprocess.run(["lake", "env", "which", "lean"], cwd=SLOT, capture_output=True, text=True, timeout=30).stdout.strip()
            lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=SLOT, capture_output=True, text=True, timeout=30).stdout.strip()
            if not lb or not lp:
                raise RuntimeError("Mini lean env probe failed")
            _env_cache[where] = (lb, lp)
        return _env_cache[where]


def verify_lean(src, stem, where, mem_mb=None):
    lb, lp = get_lean_env(where)
    m_cap = mem_mb or LEAN_MEM_MB
    t0 = time.time()
    if where == "air":
        cmd = (f'f=$(mktemp /tmp/fb_{stem}_XXXXXX.lean); cat > "$f"; '
               f'LEAN_PATH={lp!r} {lb!r} -j 1 -M {m_cap} "$f"; rc=$?; rm -f "$f"; exit $rc')
        p = subprocess.run(["ssh", *AIRK, AIRH, cmd], input=src, capture_output=True, text=True, timeout=300)
    else:
        with tempfile.TemporaryDirectory() as d:
            f = os.path.join(d, stem + ".lean")
            open(f, "w").write(src)
            p = subprocess.run(["timeout", "300", lb, "-j", "1", "-M", str(m_cap), f],
                               cwd=SLOT, env={**os.environ, "LEAN_PATH": lp}, capture_output=True, text=True)
    out = p.stdout + p.stderr
    ok = p.returncode == 0 and "error" not in out and "sorry" not in out
    return ok, out[-400:], time.time() - t0


def strip_lean_comments(s):
    out = []
    for ln in s.splitlines():
        if ln.lstrip().startswith("--"):
            continue
        out.append(ln.rstrip())
    return "\n".join(out).strip() + "\n"


def gen_and_verify_air(row, air_script, env_dict, cap, mem_mb):
    """Single multiplexed SSH round-trip on MacBook Air M5: generate + strip comments + direct lean -Werror."""
    lb, lp = get_lean_env("air")
    env_exports = " ".join(f"{k}={v!r}" for k, v in (env_dict or {}).items())
    remote_py = f"""
import json, os, re, subprocess, sys, tempfile, time
row = json.load(sys.stdin)
with tempfile.TemporaryDirectory(prefix="airfb_") as td:
    rf = os.path.join(td, row["id"] + ".row.json")
    json.dump(row, open(rf, "w"))
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.hermes/hermes-agent/venv/bin") + ":" + os.path.expanduser("~/.elan/bin") + ":/opt/homebrew/bin:" + env.get("PATH", "")
    env.update({json.dumps(env_dict or {})})
    t0 = time.time()
    p = subprocess.run(["python3", os.path.expanduser("~/sol/{air_script}"), rf, td],
                       env=env, capture_output=True, text=True, timeout={int(cap)})
    gt = time.time() - t0
    m = re.search(r"^OK\\s+(\\S+)\\s+k=(\\d+)", p.stdout, re.M)
    if p.returncode != 0 or not m:
        msg = (p.stdout + p.stderr).strip().splitlines()[-1][:80] if (p.stdout + p.stderr).strip() else str(p.returncode)
        print(json.dumps({{"status": "SKIP", "msg": msg}}))
        sys.exit(0)
    lpath, k_val = m.group(1), int(m.group(2))
    src = open(lpath, encoding="utf-8").read()
    src = "\\n".join(ln.rstrip() for ln in src.splitlines() if not ln.lstrip().startswith("--")).strip() + "\\n"
    open(lpath, "w", encoding="utf-8").write(src)
    t1 = time.time()
    env_l = dict(env, LEAN_PATH={lp!r})
    v = subprocess.run([{lb!r}, "-j", "1", "-M", "{int(mem_mb)}", lpath],
                       env=env_l, capture_output=True, text=True, timeout=300)
    lt = time.time() - t1
    vout = v.stdout + v.stderr
    if v.returncode != 0 or "error:" in vout or "sorry" in src:
        print(json.dumps({{"status": "LEAN_FAIL", "dt": lt, "msg": vout[-200:]}}))
        sys.exit(0)
    print(json.dumps({{"status": "OK", "k": k_val, "gt": gt, "lt": lt, "fname": os.path.basename(lpath), "src": src}}))
"""
    import base64 as _b64
    b64_py = _b64.b64encode(remote_py.encode("utf-8")).decode("ascii")
    p = subprocess.run(["ssh", *AIRK, AIRH, f"python3 -c 'import base64; exec(base64.b64decode(\"{b64_py}\").decode())'"],
                       input=json.dumps(row), capture_output=True, text=True, timeout=cap + 320)
    if p.returncode != 0 or not p.stdout.strip():
        return {"status": "ERR", "msg": (p.stderr or p.stdout)[-120:]}
    return json.loads(p.stdout.strip().splitlines()[-1])


def main():
    ap = argparse.ArgumentParser(description="Parallel Air/Mini direct-lean + fastpr blaster for any families.py entry")
    ap.add_argument("family", help="Family name from pipeline/families.py")
    ap.add_argument("--limit", type=int, default=60, help="Max candidates to process (0 = all)")
    ap.add_argument("--workers", type=int, default=0, help="Parallel workers (default: 6 air, 3 mini, 9 both)")
    ap.add_argument("--where", choices=("air", "mini", "both"), default="air")
    ap.add_argument("--lean-mem", type=int, default=0, help="Override Lean -M MB limit")
    ap.add_argument("--verify-only", action="store_true", help="Generate and verify in Lean in parallel without opening PRs")
    ap.add_argument("--gen-air", action="store_true", help="Run BOTH solver generation and Lean -Werror check on MacBook Air M5")
    ap.add_argument("--order", choices=("pts", "asc", "desc"), default="pts")
    ap.add_argument("--dry-run", action="store_true", help="List matching zero-open-PR candidates without running")
    args = ap.parse_args()

    all_fams = list(families.FAMILIES) + list(families.load_auto_families())
    fam = next((f for f in all_fams if f["name"] == args.family), None)
    if not fam:
        sys.exit(f"Unknown family {args.family!r}. Available: {[f['name'] for f in all_fams]}")
    if not os.path.exists(fam["gen"]):
        sys.exit(f"Generator missing: {fam['gen']}")

    workers = args.workers or (9 if args.where == "both" else (6 if args.where == "air" else 3))
    open_prs = set() if args.verify_only else snapshot_open_prs()
    board = desk_get("board")
    pat = re.compile(fam["title"])
    cands = []
    for g in board.get("gaps", []):
        if fam.get("kind") and g.get("kind") != fam["kind"]:
            continue
        if not pat.search(g.get("title") or ""):
            continue
        if g["id"] in open_prs:
            continue
        if fam.get("max_vmax") and (g.get("value_max") or 0) > fam["max_vmax"]:
            continue
        cands.append(g)

    if args.order == "pts":
        cands.sort(key=lambda g: (-(g.get("points") or 0), -int(g["id"].rsplit("-", 1)[1])))
    elif args.order == "asc":
        cands.sort(key=lambda g: int(g["id"].rsplit("-", 1)[1]))
    else:
        cands.sort(key=lambda g: -int(g["id"].rsplit("-", 1)[1]))

    if args.limit > 0:
        cands = cands[:args.limit]
    print(f"[fastblast] family={fam['name']} where={args.where} workers={workers} open_prs={len(open_prs)} todo={len(cands)} pts={sum(g.get('points') or 0 for g in cands)}", flush=True)
    if args.dry_run:
        for g in cands[:15]:
            print(f"  {g['id']:14s} pts={g.get('points',0):5d} {g.get('title','')[:90]}")
        return

    if args.where == "both":
        get_lean_env("air")
        get_lean_env("mini")
    else:
        get_lean_env(args.where)
    gen_env = {**os.environ, **(fam.get("env") or {})}
    cap = int(fam.get("cap", 45))
    mem_mb = args.lean_mem or LEAN_MEM_MB
    _rr = [0]
    _rr_lock = threading.Lock()
    # Keep Mini at <=2 concurrent lean processes while Air absorbs 2/3+ of checks
    _mini_sem = threading.Semaphore(2)

    def pick_target():
        if args.where != "both":
            return args.where
        with _rr_lock:
            _rr[0] += 1
            k = _rr[0]
        return "mini" if (k % 4 == 0) else "air"

    def run_one(g):
        u, pts = g["id"], g.get("points") or 0
        try:
            d = desk_get(f"row?gap={u}")
            row = next((x for x in d.get("gaps", []) if x.get("id") == u), None)
            if not row:
                return u, pts, "NO_ROW"
            if row.get("pr_open") or row.get("pr_numbers"):
                return u, pts, "RIVAL_PR"
            air_script = fam.get("air") or os.path.basename(fam["gen"])
            if args.gen_air and args.where in ("air", "both"):
                res = gen_and_verify_air(row, air_script, fam.get("env") or {}, cap, mem_mb)
                st_code = res.get("status")
                if st_code != "OK":
                    return u, pts, f"{st_code}:{res.get('msg','')[:70]}"
                src = res["src"]
                k_val = res["k"]
                gt, dt = res["gt"], res["lt"]
                fname = res["fname"]
                stem = fname[:-5]
                tgt = "air"
            else:
                tg0 = time.time()
                with tempfile.TemporaryDirectory() as td:
                    rf = os.path.join(td, f"{u}.json")
                    json.dump(row, open(rf, "w"))
                    p = subprocess.run(["python3", fam["gen"], rf, td], env=gen_env, capture_output=True, text=True, timeout=cap)
                    m_ok = re.search(r"^OK\s+(\S+)\s+k=(\d+)", p.stdout, re.M)
                    if p.returncode != 0 or not m_ok:
                        return u, pts, f"SKIP:{(p.stdout + p.stderr).strip().splitlines()[-1][:60] if (p.stdout + p.stderr).strip() else p.returncode}"
                    lean_path, k_val = m_ok.group(1), int(m_ok.group(2))
                    src = strip_lean_comments(open(lean_path).read())
                    fname = os.path.basename(lean_path)
                    stem = fname[:-5]
                gt = time.time() - tg0
                tgt = pick_target()
                if tgt == "mini" and args.where == "both":
                    with _mini_sem:
                        ok, err, dt = verify_lean(src, stem, tgt, mem_mb=mem_mb)
                else:
                    ok, err, dt = verify_lean(src, stem, tgt, mem_mb=mem_mb)
                if not ok:
                    return u, pts, f"LEAN_FAIL({tgt},{dt:.1f}s):{err[:70]}"
            if args.verify_only:
                return u, pts, f"VERIFIED ({tgt}: k={k_val} gen={gt:.2f}s lean={dt:.1f}s sz={len(src)//1024}KB)"
            pr_file = (
                f"lean/PEqualNP/Outside/V_{u[2:].replace('-', '_')}__k{k_val}.lean"
                if row.get("kind") == "value" or k_val > 0
                else (row.get("file") or f"lean/PEqualNP/Outside/{stem}.lean")
            )
            for _ in range(4):
                try:
                    n = fastpr.open_pr(u, pr_file, src)
                    return u, pts, f"PR#{n} ({tgt}: gen={gt:.1f}s lean={dt:.1f}s k={k_val})"
                except Exception as e:
                    if "secondary rate" in repr(e).lower():
                        time.sleep(62)
                        continue
                    raise
            return u, pts, "COOL_SKIP"
        except Exception as e:
            return u, pts, f"ERR:{repr(e)[:70]}"

    opened = []
    with ThreadPoolExecutor(max_workers=workers) as ex:
        for f in as_completed([ex.submit(run_one, g) for g in cands]):
            r = f.result()
            print(" ", r, flush=True)
            if str(r[2]).startswith("PR#") or str(r[2]).startswith("VERIFIED"):
                opened.append(r)
    label = "verified" if args.verify_only else "verified PRs opened"
    print(f"[fastblast] DONE: {len(opened)}/{len(cands)} {label} ({sum(x[1] for x in opened)} pts)", flush=True)


if __name__ == "__main__":
    main()
