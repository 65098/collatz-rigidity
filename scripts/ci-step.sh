#!/usr/bin/env bash
# Preserve the command status and surface diagnostics in the public job summary.
set -euo pipefail
log=$(mktemp)
trap 'rm -f "$log"' EXIT
if "$@" 2>&1 | tee "$log"; then exit 0; else status=$?; fi
{
  echo '### Failed verification step'
  echo ' ```text'
  tail -c 5000 "$log"
  echo
  echo ' ```'
} >> "$GITHUB_STEP_SUMMARY"
exit "$status"
