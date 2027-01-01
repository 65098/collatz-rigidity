#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export DENSITY_WORK="$PWD/.lake/proof-inputs"
export PAPER_USE_BRIDGE=1
unset ACCEPT_PAPER LEAN_PATH LEAN_SRC_PATH
cmp lean-toolchain External/lean-toolchain
sha256sum --quiet -c PaperII/manuscript.sha256
sha256sum --quiet -c scripts/bridge.sha256
(cd Snapshot && sha256sum --quiet -c snapshot.sha256)
if [[ ! -d "$DENSITY_WORK" ]]; then
  bash scripts/restore_objects.sh
fi
(cd "$DENSITY_WORK" && sha256sum --quiet -c ../../scripts/objects.sha256)
python3 scripts/verify_supplements.py
