#!/usr/bin/env bash
# Run with the preceding proof modules available on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
base="$here/../src/.lake/build/ir/Plus/GridDisk.c"
orig="$here/../audit/original504"
test -s "$base"
for mod in Words Patterns Driver AngleDriver; do
  (cd ../disks && lean -o "$out/$mod.olean" -c "$out/$mod.c" "$mod.lean")
done
leanc -O3 "$base" "$out"/{Words,Driver}.c -o "$out/census"
leanc -O3 "$base" "$out"/{Words,Patterns,AngleDriver}.c -o "$out/fast"
for mod in LinearForms TableBounds GridProjection Wire Stream; do
  lean -o "$out/$mod.olean" -c "$out/$mod.c" "$mod.lean"
done
leanc -O3 "$base" "$out"/{Words,Patterns,LinearForms,TableBounds,GridProjection,Wire,Stream}.c -o "$out/Stream"
g++ -std=c++17 -O3 -I"$orig" -DQUOTIENT ../disks/reference.cpp -o "$out/after"
g++ -std=c++17 -O3 -ffp-contract=off -I"$orig" suggest.cpp -o "$out/suggest"
cd "$out"
python3 -B "$orig/disks.py" 7 8 9 >historical.log
for k in 7 8 9; do
  for ((r=4;r<=k;r++)); do
    ./census "$k" "$r" "$k$r.txt" >"$k$r.log" 2>>driver.log
  done
  ./after "ordered$k.txt" "weight$k.txt" <"disk$k.txt"
  cmp "ordered$k.txt" "$here/ordered$k.txt"
done
python3 -B "$here/orient.py" plan "$out" "$out" | diff -u "$here/maps.log" -
for k in 7 8 9; do
  cmp "all$k.txt" "$here/all$k.txt"
  (cd "$here" && lean -j1 --run LabelsDriver.lean "$out" "$out" "$k")
done | diff -u "$here/labels.log" -
echo "Verified all label changes, including discarded inputs."
if [[ "$#" = 1 && "$1" = --labels ]]; then exit 0; fi
python3 -B "$here/profile.py" "$out" "$out" | diff -u "$here/profile.log" -
python3 -B "$here/orient.py" run "$out" | diff -u "$here/second.log" -
for k in 7 8 9; do
  cmp "$here/second$k.txt" "second$k.txt"
done
for k in 7 8;do
  gzip -dc "$here/more$k.txt.gz" | cmp - "more$k.txt"
done
cmp "$here/more9.txt" more9.txt
python3 -B "$here/bindings.py" all9.txt more9.txt .
cmp "$here/mirrors.txt" transports.txt
sed -n -E '/^ ⟨[0-9]+,[0-9]+,[0-9]+,\[/ {s/^ //;s/,$//;p;}' "$here/ExtraLedger.lean" | cmp - data81.txt
python3 -B "$here/locate.py" mirror "$out" | diff -u "$here/positions-mirror.log" -
echo "All additional direction counts, arithmetic residuals and matches agree."
