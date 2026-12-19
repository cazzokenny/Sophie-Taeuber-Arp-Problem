#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
lake build
for mod in $(cut -d' ' -f2 Poly.lean); do
 printf 'Checking %s\n' "$mod"
 lake env leanchecker --verbose "$mod"
 printf 'Passed %s\n' "$mod"
done
