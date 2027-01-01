#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
unset LEAN_PATH LEAN_SRC_PATH
consumer=$(mktemp -d)
trap 'rm -rf -- "$consumer"' EXIT
cp lean-toolchain "$consumer"
case "${1:-both}" in
  PaperI|PaperII) cp "examples/Use$1.lean" "$consumer/Reader.lean" ;;
  both) printf 'import Collatz.PaperI\nimport Collatz.PaperII\n#check Assembly.wide_inverse_tree\n#check PaperTernary.bandBound\n' >"$consumer/Reader.lean" ;;
  *) exit 2 ;;
esac
cd "$consumer"
cat >lakefile.toml <<TOML
name = "reader"
defaultTargets = ["Reader"]

[[require]]
name = "collatz-papers"
path = "$root/downstream"

[[lean_lib]]
name = "Reader"
TOML
lake update
lake build
lake env lean Reader.lean
