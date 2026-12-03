#!/usr/bin/env python3
import os, subprocess, sys
GEN = os.path.expanduser("~/pequalnp-auto/pipeline/sol/onegen.py")
if not os.path.isfile(GEN):
    print("missing onegen.py", file=sys.stderr)
    sys.exit(1)
raise SystemExit(subprocess.run([sys.executable, GEN, *sys.argv[1:]]).returncode)
