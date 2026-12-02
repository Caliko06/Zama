"""Package console entrypoint (`zama`) for pip / pipx installations."""
from __future__ import annotations

import importlib.machinery
import importlib.util
from pathlib import Path


def main() -> int:
    script = Path(__file__).resolve().parent.parent / "zama"
    loader = importlib.machinery.SourceFileLoader("zama_entrypoint", str(script))
    spec = importlib.util.spec_from_loader("zama_entrypoint", loader)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return int(mod.main())


if __name__ == "__main__":
    raise SystemExit(main())
