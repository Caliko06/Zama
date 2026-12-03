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

AIRH = "angel1@100.123.252.86"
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


def verify_lean(src, stem, where):
    lb, lp = get_lean_env(where)
    t0 = time.time()
    if where == "air":
        cmd = (f'f=$(mktemp /tmp/fb_{stem}_XXXXXX.lean); cat > "$f"; '
               f'LEAN_PATH={lp!r} {lb!r} -j 1 -M {LEAN_MEM_MB} "$f"; rc=$?; rm -f "$f"; exit $rc')
        p = subprocess.run(["ssh", *AIRK, AIRH, cmd], input=src, capture_output=True, text=True, timeout=300)
    else:
        with tempfile.TemporaryDirectory() as d:
            f = os.path.join(d, stem + ".lean")
            open(f, "w").write(src)
            p = subprocess.run(["timeout", "300", lb, "-j", "1", "-M", str(LEAN_MEM_MB), f],
                               cwd=SLOT, env={**os.environ, "LEAN_PATH": lp}, capture_output=True, text=True)
    out = p.stdout + p.stderr
    ok = p.returncode == 0 and "error" not in out and "sorry" not in out
    return ok, out[-400:], time.time() - t0


def main():
    ap = argparse.ArgumentParser(description="Parallel Air/Mini direct-lean + fastpr blaster for any families.py entry")
    ap.add_argument("family", help="Family name from pipeline/families.py")
    ap.add_argument("--limit", type=int, default=60, help="Max candidates to process (0 = all)")
    ap.add_argument("--workers", type=int, default=0, help="Parallel workers (default: 6 on air, 3 on mini)")
    ap.add_argument("--where", choices=("air", "mini"), default="air")
    ap.add_argument("--order", choices=("pts", "asc", "desc"), default="pts")
    ap.add_argument("--dry-run", action="store_true", help="List matching zero-open-PR candidates without running")
    args = ap.parse_args()

    all_fams = list(families.FAMILIES) + list(families.load_auto_families())
    fam = next((f for f in all_fams if f["name"] == args.family), None)
    if not fam:
        sys.exit(f"Unknown family {args.family!r}. Available: {[f['name'] for f in all_fams]}")
    if not os.path.exists(fam["gen"]):
        sys.exit(f"Generator missing: {fam['gen']}")

    workers = args.workers or (6 if args.where == "air" else 3)
    open_prs = snapshot_open_prs()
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

    get_lean_env(args.where)
    gen_env = {**os.environ, **(fam.get("env") or {})}
    cap = int(fam.get("cap", 45))

    def run_one(g):
        u, pts = g["id"], g.get("points") or 0
        try:
            d = desk_get(f"row?gap={u}")
            row = next((x for x in d.get("gaps", []) if x.get("id") == u), None)
            if not row:
                return u, pts, "NO_ROW"
            with tempfile.TemporaryDirectory() as td:
                rf = os.path.join(td, f"{u}.json")
                json.dump(row, open(rf, "w"))
                p = subprocess.run(["python3", fam["gen"], rf, td], env=gen_env, capture_output=True, text=True, timeout=cap)
                if p.returncode != 0 or not p.stdout.startswith("OK "):
                    return u, pts, f"SKIP:{(p.stdout + p.stderr).strip().splitlines()[-1][:60] if (p.stdout + p.stderr).strip() else p.returncode}"
                lean_path = p.stdout.split()[1]
                src = open(lean_path).read()
                stem = os.path.basename(lean_path)[:-5]
            ok, err, dt = verify_lean(src, stem, args.where)
            if not ok:
                return u, pts, f"LEAN_FAIL({dt:.1f}s):{err[:70]}"
            for _ in range(4):
                try:
                    n = fastpr.open_pr(u, row.get("file") or f"lean/PEqualNP/Outside/{stem}.lean", src)
                    return u, pts, f"PR#{n} ({args.where}={dt:.1f}s)"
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
            if str(r[2]).startswith("PR#"):
                opened.append(r)
    print(f"[fastblast] DONE: {len(opened)}/{len(cands)} verified PRs opened ({sum(x[1] for x in opened)} pts)", flush=True)


if __name__ == "__main__":
    main()
