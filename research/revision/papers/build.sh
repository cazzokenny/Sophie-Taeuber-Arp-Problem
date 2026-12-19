#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
for f in Front.tex [01][0-9]-*.tex; do
  for pass in 1 2; do
    xelatex -halt-on-error -interaction=nonstopmode "$f"
  done
done
python3 bind.py ../Hexagon-Papers.pdf
