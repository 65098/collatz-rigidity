#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Use a fresh directory and avoid resolving imports from a caller's local package path.
python3 - <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil, os, subprocess
with TemporaryDirectory(prefix='collatz-clean-') as d:
    shutil.copytree('.', d, dirs_exist_ok=True, ignore=shutil.ignore_patterns('.lake','.git','__pycache__','*.olean','*.ilean','*.olean.*'))
    env = {k:v for k,v in os.environ.items() if k not in ('LEAN_PATH','LEAN_SRC_PATH','LAKE_BUILD_DIR')}
    subprocess.run(['bash','scripts/verify.sh'], cwd=d, env=env, check=True)
PY
