#!/usr/bin/env python3
"""onenot8: "At fan-in two, one NOT gate saves nothing on edges ..." (8-vertex edge functions).
Vendored generator (vendor/pipeline/sol/onegen.py -> on8s/gen.py): kissat witness search (witness.py), certificate built by
on8s/make.py on the shape of the merged references in on8s/refs, small cases by gen_onenot8.py + theo/liveg.
Needs kissat on PATH and PNP_REPO pointing at a pequalnp-proofs clone (template lean/PEqualNP/Outside/L_meta_11525.lean).
Optional: ON8_AIR=user@host runs the witness search on another Mac over ssh (witness.py copied to ~/on8s-mini).
Prints `OK <path> k=0`."""
import os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
raise SystemExit(subprocess.run([sys.executable, os.path.join(HERE, "vendor", "pipeline", "sol", "onegen.py"), *sys.argv[1:]]).returncode)
