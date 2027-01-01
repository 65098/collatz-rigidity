#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
bash scripts/verify.sh
bash External/verify.sh "$@"
sha256sum --check PaperI/sources.sha256
python3 PaperI/verify.py
for audit in audit_goal_semantics scan_semantics audit_intermediate_semantics audit_semantic_targets; do
  python3 "scripts/$audit.py"
done
python3 scripts/check_unified.py
python3 scripts/verify_supplements.py
