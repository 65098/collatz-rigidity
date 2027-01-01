#!/usr/bin/env bash
# Build a separate project against a Git revision. No shared compiled project files.
set -euo pipefail
cd "$(dirname "$0")/.."
repo=$PWD
rev=$(git rev-parse HEAD)
unset LEAN_PATH LEAN_SRC_PATH DENSITY_WORK DENSITY_LEAN_BIN ACCEPT_PAPER
consumer=$(mktemp -d)
trap 'rm -rf -- "$consumer"' EXIT
cp lean-toolchain "$consumer/"
cd "$consumer"
cat > lakefile.toml <<TOML
name = "reader"
defaultTargets = ["Reader"]

[[require]]
name = "collatz-papers"
git = "$repo"
rev = "$rev"
subDir = "downstream"

[[lean_lib]]
name = "Reader"
TOML
cat > Reader.lean <<'LEAN'
import Collatz.PaperI
import Collatz.PaperII

#check PaperTernary.bandBound
#check Assembly.wide_inverse_tree
#print axioms PaperTernary.bandBound
#print axioms Assembly.wide_inverse_tree
LEAN
lake update
dep=.lake/packages/collatz-papers
test "$(git -C "$dep" rev-parse HEAD)" = "$rev"
# Seed only the download cache. The verifier checks all inputs before use.
if [[ -d "$repo/.lake/downloads" ]]; then
  mkdir -p "$dep/.lake/downloads"
  for f in "$repo"/.lake/downloads/{*.ltar,objects.tar.zst}; do
    if [[ -s "$f" ]]; then cp "$f" "$dep/.lake/downloads/"; fi
  done
fi
lake build
lake env lean Reader.lean
echo "Joint Git import passed at $rev"
