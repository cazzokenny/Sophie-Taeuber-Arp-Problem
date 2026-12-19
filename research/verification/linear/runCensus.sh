#!/usr/bin/env bash
# Called inside lake env with the build of Plus already present.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
base="$here/../src/.lake/build/ir/Plus/GridDisk.c"
orig="$here/../audit/original504"
test -s "$base"
for mod in Words Patterns; do
  (cd ../disks && lean -o "$out/$mod.olean" -c "$out/$mod.c" "$mod.lean")
done
for mod in LinearForms TableBounds GridProjection Wire Stream Inspect; do
  lean -o "$out/$mod.olean" -c "$out/$mod.c" "$mod.lean"
done
for mod in Stream Inspect; do
  leanc -O3 "$base" "$out"/{Words,Patterns,LinearForms,TableBounds,GridProjection,Wire}.c "$out/$mod.c" -o "$out/$mod"
done
g++ -std=c++17 -O3 -I"$orig" ../disks/reference.cpp -o "$out/before"
g++ -std=c++17 -O3 -I"$orig" -DQUOTIENT ../disks/reference.cpp -o "$out/after"
g++ -std=c++17 -O3 -ffp-contract=off -I"$orig" suggest.cpp -o "$out/suggest"
cd "$out"
python3 -B "$orig/disks.py" 7 8 9 >historical.log
for k in 7 8 9;do
  ./after "ordered$k.txt" "weight$k.txt" < "disk$k.txt"
done
python3 -B "$here/census.py" "$out" 7 8 9 | diff -u "$here/census.log" -
for k in 7 8 9;do
  cmp "$here/counts$k.txt" "counts$k.txt"
done
for k in 7 8;do
  gzip -dc "$here/left$k.txt.gz" | cmp - "left$k.txt"
done
cmp "$here/left9.txt" left9.txt
python3 -B "$here/bindings.py" ordered9.txt left9.txt .
cmp "$here/transports.txt" transports.txt
sed -n -E '/^ ⟨[0-9]+,[0-9]+,[0-9]+,\[/ {s/^ //;s/,$//;p;}' "$here"/Terminals*.lean | cmp - data81.txt
python3 -B "$here/locate.py" base "$out" | diff -u "$here/positions-base.log" -
echo "All per-disk counts, residual lists and rendered terminal data agree."
