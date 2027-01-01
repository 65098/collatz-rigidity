#!/usr/bin/env bash
# Use the exports produced by lake build PaperI / PaperII. No downloads here.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
cache="$root/.lake/paper-imports"
work="$root/.lake/proof-inputs"
if [[ $# -eq 0 ]]; then
  echo "Usage from checkout root: bash scripts/paper-lean.sh FILE.lean | --print-path" >&2
  exit 2
fi
if [[ ! -d "$work" || ! -d "$cache" ]]; then
  echo "No paper imports. Run lake build PaperI or lake build PaperII first." >&2
  exit 1
fi
ready=0
for name in PaperI PaperII; do
  if [[ -f "$cache/$name.sha256" ]]; then
    if ! sha256sum --quiet -c "$cache/$name.sha256" ||
       ! sha256sum --quiet -c "$name/sources.sha256"; then
      echo "Stale import. Run lake build $name again." >&2
      exit 1
    fi
    ready=1
  fi
done
if (( ! ready )); then
  echo "No completed exports. Run lake build PaperI or lake build PaperII first." >&2
  exit 1
fi
paths=("$cache" "$work/bridge" "$root/.lake/build/lib/lean"
       "$work/upstream/.lake/build/lib/lean" "$work"/deps/*/.lake/build/lib/lean)
export LEAN_PATH
LEAN_PATH=$(IFS=:; echo "${paths[*]}")
unset LEAN_SRC_PATH
export ELAN_TOOLCHAIN
ELAN_TOOLCHAIN=$(<lean-toolchain)
if [[ "$1" == --print-path ]]; then
  printf '%s\n' "$LEAN_PATH"
else
  exec lean "$@"
fi
