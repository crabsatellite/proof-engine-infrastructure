from __future__ import annotations

import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "src"))

from proof_engine.install_cli import main


if __name__ == "__main__":
    raise SystemExit(main())
