"""ROW.json OUTDIR -> V_meta_<N>__k<k>.lean, 5x5 one-active-row-and-column value family (k=2..12).
Uses LiveL + gkey + rect/grade kernel from sol/templates/one_livel.lean and C++ solver sol/ra/one_livel.
Prints 'OK <path> k=<k>'."""
import json
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))


def main() -> None:
    if len(sys.argv) < 3:
        print("usage: valuegen_onel.py <row.json> <out_dir>", file=sys.stderr)
        sys.exit(1)
    row = json.load(open(sys.argv[1]))
    out_dir = sys.argv[2]
    if "gaps" in row:
        m_uid = re.search(r"(L-meta-\d+)", os.path.basename(sys.argv[1]))
        assert m_uid, "cannot infer gap id from filename"
        uid_s = m_uid.group(1)
        row = next(g for g in row["gaps"] if g["id"] == uid_s)

    N = int(re.search(r"(\d+)$", row["id"]).group(1))
    T = int(re.search(r"table (\d+)", row["title"]).group(1))
    assert row["title"].startswith("On one active row and one active column"), "other family"

    cgp_t = os.environ.get("ONE_LIVEL_CGP_T", "2.0")
    lb_t = os.environ.get("ONE_LIVEL_LB_T", "25.0")
    max_k = int(os.environ.get("ONE_LIVEL_MAXK", "12"))

    os.makedirs(out_dir, exist_ok=True)
    fd, cert_tmp = tempfile.mkstemp(prefix=f"onel_{N}_", suffix=".lean_frag")
    os.close(fd)
    try:
        exe = os.path.join(HERE, "one_livel")
        r = subprocess.run([exe, str(T), cgp_t, lb_t, cert_tmp], capture_output=True, text=True)
        if r.returncode != 0:
            print(f"FAIL one_livel rc={r.returncode} {r.stdout.strip()} {r.stderr[-300:].strip()}", file=sys.stderr)
            sys.exit(r.returncode)

        lines = r.stdout.splitlines()
        if not lines or not lines[0].startswith("OK "):
            print(f"SKIP {lines[0] if lines else 'empty'}")
            sys.exit(0)

        m_k = re.search(r"\bk=(\d+)\b", lines[0])
        k = int(m_k.group(1))
        if k > max_k or k < 2:
            print(f"SKIP k={k} outside 2..{max_k}")
            sys.exit(0)

        kv = {}
        for ln in lines[1:]:
            if " " in ln:
                key, val = ln.split(" ", 1)
                kv[key] = val

        nn = int(kv["NN"])
        cert = open(cert_tmp).read()
        tmpl = open(os.path.join(HERE, "one_livel.lean")).read()
        uid = f"V_meta_{N}__k{k}"

        repls = [
            ("__UID__", uid),
            ("__NN2__", str(2 * nn)),
            ("__NN__", str(nn)),
            ("__AA__", kv["AA"]),
            ("__HX__", kv["HX"]),
            ("__HY__", kv["HY"]),
            ("__SEGSX__", kv["SEGSX"]),
            ("__SEGSY__", kv["SEGSY"]),
            ("__RAWP__", kv["RAWP"]),
            ("__T__", str(T)),
            ("__K__", str(k)),
            ("__WIT__", kv["WIT"]),
            ("__CERT__", cert),
        ]
        s = tmpl
        for a, b in repls:
            s = s.replace(a, b)

        out_path = os.path.join(out_dir, uid + ".lean")
        with open(out_path, "w") as f:
            f.write(s)
        print(f"OK {out_path} k={k}")
    finally:
        if os.path.exists(cert_tmp):
            os.remove(cert_tmp)


if __name__ == "__main__":
    main()
