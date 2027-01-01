#!/usr/bin/env bash
# Offline preflight. Do not invoke elan proxies, install tools or create caches.
set -eu
cd "$(dirname "$0")/.."
status=0
fail() { printf 'ERROR  %s\n' "$*" >&2; status=1; }
platform=$(uname -sm)
printf 'Host   %s\n' "$platform"
[[ "$platform" == 'Linux x86_64' ]] || fail 'Use Linux x86-64 for the cached proof path.'
for tool in lean lake python3 git flock curl zstd tar sha256sum cmp awk xargs mktemp; do
  command -v "$tool" >/dev/null || fail "Missing $tool on PATH"
done
if command -v python3 >/dev/null; then
  python3 -IB -c 'import sys; print("Python", sys.version.split()[0]); sys.exit(sys.version_info < (3,11))' ||
    fail 'Python 3.11+ required'
fi
if command -v curl >/dev/null; then
  flags=$(curl -q --help all)
  [[ "$flags" == *--parallel-max* && "$flags" == *--remove-on-error* ]] ||
    fail 'Use curl with --parallel-max and --remove-on-error'
fi
pin=$(<lean-toolchain)
printf 'Pin    %s\n' "$pin"
cmp -s lean-toolchain External/lean-toolchain || fail 'Toolchain pins differ'
[[ "${ELAN_TOOLCHAIN:-$pin}" == "$pin" && -z "${DENSITY_LEAN_BIN:-}" ]] ||
  fail 'Unset ELAN_TOOLCHAIN and DENSITY_LEAN_BIN for a standard checkout'
if compiler=$(type -P lean); then
  # A direct distribution includes leantar. For elan inspect the installed
  # distribution instead of invoking the shim, which may start a download.
  bin=$(dirname "$(readlink -f "$compiler")")
  if [[ ! -x "$bin/leantar" ]]; then
    name=${pin//\//--}
    bin="${ELAN_HOME:-$HOME/.elan}/toolchains/${name//:/---}/bin"
  fi
  if [[ -x "$bin/lean" && -x "$bin/lake" && -x "$bin/leantar" ]]; then
    version=$("$bin/lean" --version)
    printf '%s\n' "$version"
    [[ "$version" == *'version 4.30.0-rc2,'*3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc* ]] ||
      fail 'Unexpected Lean build'
  else
    fail 'Pinned distribution not found. Run lean --version from the repository root with elan.'
  fi
fi
df -h .
if [[ -d .lake/proof-inputs ]]; then
  echo 'Inputs present. The verifier will check their hashes.'
else
  echo 'Inputs absent. First verification may download dependencies. Allow about 8 GB beyond Lean.'
fi
if (( status )); then exit 1; fi
echo 'Preflight passed. No proofs or downloads checked.'
