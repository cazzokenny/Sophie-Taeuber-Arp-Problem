#!/usr/bin/env bash
# Run after the preceding proof layers and a Lake build of src.
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
mkdir "$out/bin"
export PYTHONDONTWRITEBYTECODE=1
for mod in RunSystems RunCharts RunDisk RunWindow AngleDriver Stream; do
  python3 -B build.py "$out/bin" "$mod"
done
ln -s AngleDriver "$out/bin/fast"
g++ -std=c++17 -O3 -ffp-contract=off -I../audit/original504 ../linear/suggest.cpp -o "$out/bin/suggest"
python3 -B direct.py "$out/bin" "$out" | diff -u direct.log -
python3 -B route.py "$out" 7 8
python3 -B replay.py "$out" | diff -u executed.log -
python3 -B ../blocks/replay.py "$out" | diff -u ../blocks/replayed.log -
python3 -B ../seven/replay.py "$out" | diff -u ../seven/replayed.log -
python3 -B ../eight/replay.py "$out" | diff -u ../eight/replayed.log -
echo "All compiled arithmetic checks passed."
