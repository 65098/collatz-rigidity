set -euo pipefail
root=$PWD
# The caller selects Lean by version and commit.
export MATHLIB_CACHE_DIR="$root/cache"
export LEAN_PATH="$root/cachetool"
export LEAN_SRC_PATH="$root/deps/mathlib"
mkdir -p cachetool cache deps/mathlib/.lake/packages
for p in "$root"/deps/*; do
  mkdir -p "$p/.lake"
  if [[ ${p##*/} != mathlib ]];then
    ln -sfn "$p" "deps/mathlib/.lake/packages/${p##*/}"
    export LEAN_SRC_PATH="$LEAN_SRC_PATH:$p"
  fi
done
cd deps/batteries
for p in Batteries/Data/Array/Match Batteries/Data/String/Basic Batteries/Data/String/Matcher;do
  mkdir -p "$LEAN_PATH/${p%/*}"
  lean -o "$LEAN_PATH/$p.olean" "$p.lean"
done
cd ../mathlib
mkdir -p "$LEAN_PATH/Cache"
for p in Lean Init IO Hashing Requests;do lean -o "$LEAN_PATH/Cache/$p.olean" Cache/$p.lean; done
# Propagate manifest errors to the caller. An empty argument list would
# otherwise request all of Mathlib, which can exhaust a hosted runner.
imports=$(python3 - <<'PY'
import json
from pathlib import Path

names = json.loads(Path("../../upstream/assembly.json").read_text())["external_imports"]
modules = [name for name in names if name.startswith("Mathlib.")]
if not modules:
    raise SystemExit("Expected Mathlib imports in the upstream assembly")
print(*modules, sep="\n")
PY
)
mapfile -t modules <<< "$imports"
lean --run Cache/Main.lean --repo=leanprover-community/mathlib4 get "${modules[@]}"
