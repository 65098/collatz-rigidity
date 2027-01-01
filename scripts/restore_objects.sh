#!/usr/bin/env bash
# Run from the repository root. External Lean is never compiled here.
set -euo pipefail
rev=841ecbc86f0f366203ebbd28662f03d78d1909f7
digest=7e5836cc3f3ddae350cbbe78b7daf3c98cc16345b5cdcbaa0e814513aacf2080
sha256sum --quiet -c scripts/bridge.sha256
base="$PWD/.lake/downloads"
mkdir -p "$base"
if [[ ! -f "$base/objects.tar.zst" ]]; then
  git init -q "$base/repo"
  git -C "$base/repo" fetch --depth=1 https://github.com/65098/collatz-conjecture.git "$rev"
  for part in aa ab ac ad ae af; do git -C "$base/repo" show "$rev:part-$part"; done >"$base/objects.tmp"
  mv "$base/objects.tmp" "$base/objects.tar.zst"
fi
echo "$digest  $base/objects.tar.zst" | sha256sum -c -
manifest="$PWD/scripts/mathlib.sha256"
(
  cd "$base"
  awk '{print $2}' "$manifest" | while read -r file; do
    if [[ ! -s $file ]]; then
      printf 'url = "https://lakecache.blob.core.windows.net/mathlib4/f/%s"\noutput = "%s"\n' "$file" "$file"
    fi
  done >requests
  if [[ -s requests ]]; then
    curl -fsS --retry 5 --parallel --parallel-max 12 --remove-on-error -K requests
  fi
  sha256sum --quiet -c "$manifest"
)
dest="$PWD/.lake/proof-inputs"
if [[ -e "$dest" ]]; then
  echo "Use a fresh .lake/proof-inputs directory" >&2
  exit 1
fi
tmp=$(mktemp -d "$PWD/.lake/restore.XXXXXX")
tar -xf "$base/objects.tar.zst" -C "$tmp"
tool="$(lean --print-prefix)/bin/leantar"
(cd "$tmp/deps/mathlib"; awk -v dir="$base/" '{print dir $2}' "$manifest" | xargs "$tool" -x)
for p in "$tmp"/deps/mathlib/.lake/packages/*; do
  mv "$p/.lake" "$tmp/deps/${p##*/}/"
done
mv "$tmp" "$dest"
