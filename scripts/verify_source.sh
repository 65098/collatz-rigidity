#!/usr/bin/env bash
# Recompile project proofs in an isolated checkout, with official Mathlib ltars only.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-all}" in
  PaperII|all) scope=${1:-all} ;;
  *) echo 'usage: bash scripts/verify_source.sh [PaperII|all]' >&2; exit 2 ;;
esac
[[ $# -le 1 ]] || exit 2
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LAKE_BUILD_DIR LAKE_PACKAGES_DIR
unset CORE_LEAN DENSITY_LEAN_BIN ACCEPT_PAPER PAPER_USE_BRIDGE
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2} JOBS=${JOBS:-3} ACCEPT_JOBS=${ACCEPT_JOBS:-3}
source_root=$PWD
sandbox=$(mktemp -d "${TMPDIR:-/tmp}/collatz-source.XXXXXXXX")
trap 'rm -rf -- "$sandbox"' EXIT
sandbox=$(realpath "$sandbox")
mkdir "$sandbox/project"
# Copy tracked sources from the working tree, excluding all local build directories.
if [[ -e .git ]]; then
  git ls-files -z | tar --null -T - -cf - | tar -C "$sandbox/project" -xf -
else
  # A release tarball has no Git index. Run this from a clean extraction.
  tar --exclude=.lake --exclude=.git --exclude=dist --exclude=__pycache__ -cf - . |
    tar -C "$sandbox/project" -xf -
fi
cd "$sandbox/project"
if find . \( -name '*.olean*' -o -name '*.ir' -o -name .lake \) -print -quit | grep -q .; then
  echo 'Unexpected tracked build artifacts' >&2
  exit 1
fi
bash scripts/doctor.sh
sha256sum --quiet -c scripts/bridge.sha256
(cd Snapshot && sha256sum --quiet -c snapshot.sha256)
sha256sum --quiet -c PaperII/manuscript.sha256
export DENSITY_WORK="$sandbox/inputs"
mkdir -p "$DENSITY_WORK/deps/mathlib" "$sandbox/ltar"
manifest="$PWD/scripts/mathlib.sha256"
tool="$(lean --print-prefix)/bin/leantar"
echo "Checking official Mathlib archives for $scope"
(
  cd "$sandbox/ltar"
  # An existing cache can seed only individually verified Mathlib archives.
  while read -r digest file; do
    if [[ -s "$source_root/.lake/downloads/$file" ]]; then
      cp "$source_root/.lake/downloads/$file" .
    else
      printf 'url = "https://lakecache.blob.core.windows.net/mathlib4/f/%s"\noutput = "%s"\n' "$file" "$file"
    fi
  done <"$manifest" >requests
  if [[ -s requests ]]; then
    curl -qfsS --retry 5 --parallel --parallel-max 12 --remove-on-error -K requests
  fi
  sha256sum --quiet -c "$manifest"
)
if [[ $scope == all ]]; then
  echo 'Preparing pinned upstream sources'
  # Copy only archives listed in the source manifest, never extracted objects.
  while read -r digest file; do
    if [[ $file != */* && -s "$source_root/.lake/density/$file" ]]; then
      cp "$source_root/.lake/density/$file" "$DENSITY_WORK/"
    fi
  done <External/archives.sha256
  (cd "$DENSITY_WORK" && python3 "$sandbox/project/External/prepare.py")
fi
(
  cd "$DENSITY_WORK/deps/mathlib"
  awk -v dir="$sandbox/ltar/" '{print dir $2}' "$manifest" | xargs "$tool" -x
  for p in .lake/packages/*; do
    mkdir -p "../${p##*/}"
    mv "$p/.lake" "../${p##*/}/"
  done
)
if [[ $scope == PaperII ]]; then
  # Follow the Paper II import closure. Compile its bridge after the core imports.
  python3 scripts/source_paper2.py
  python3 scripts/verify_supplements.py PaperII
else
  # The --resume entry skips the network bootstrap. No upstream, local or
  # bridge object from another run can be present in this fresh workspace.
  [[ ! -e $DENSITY_WORK/upstream/.lake && ! -e $DENSITY_WORK/local && ! -e $DENSITY_WORK/bridge ]]
  bash scripts/verify_full.sh --resume
fi
echo "Source check passed: $scope"
