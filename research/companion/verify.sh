#!/bin/sh
set -eu
cd "$(dirname "$0")"
for name in cases rectangles aux network tails cube independent
do
  echo "Checking $name"
  python3 -B "calc/$name.py"
done
sha256sum -c --quiet SHA256SUMS
echo 'All recalculations and digest comparisons passed.'
