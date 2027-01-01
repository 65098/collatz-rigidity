#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c PaperII/manuscript.sha256
for paper in PaperI PaperII; do
  out="dist/manuscripts/$paper"
  mkdir -p "$out"
  for pass in 1 2; do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory="$out" "$paper/main.tex"
  done
  test -s "$out/main.pdf"
  if grep -E 'undefined references|undefined citations|multiply defined' "$out/main.log"; then
    exit 1
  fi
done
