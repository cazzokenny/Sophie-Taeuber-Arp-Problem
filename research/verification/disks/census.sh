#!/usr/bin/env bash
# Run under the package's Lean environment with check.sh --census.
set -euo pipefail
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
here=$PWD
export LEAN_PATH="$out:$LEAN_PATH"
src="$here/../src/.lake/build/ir/Plus/GridDisk.c"
test -s "$src"
for mod in Words Patterns Driver AngleDriver; do
  lean -o "$out/$mod.olean" -c "$out/$mod.c" "$mod.lean"
done
leanc -O3 "$src" "$out/Words.c" "$out/Driver.c" -o "$out/census"
leanc -O3 "$src" "$out/Words.c" "$out/Patterns.c" "$out/AngleDriver.c" -o "$out/fast"
orig="$here/../audit/original504"
g++ -std=c++17 -O3 -I"$orig" reference.cpp -o "$out/before"
g++ -std=c++17 -O3 -I"$orig" -DQUOTIENT reference.cpp -o "$out/after"
cd "$out"
for k in 7 8 9; do
  for ((r=4;r<=k;r++)); do
    ./census "$k" "$r" "$k$r.txt" > "$k$r.log" 2>>driver.log
  done
done
python3 -B "$here/compare.py" "$out" | diff -u "$here/disks.log" -
echo "All 15 disk sets agree."
python3 -B "$orig/disks.py" 7 8 9 >historical.log
for k in 7 8; do
  ./after unused.txt wide.txt wide < "disk$k.txt"
  awk -v k="$k" '{s+=$1} END {print k,NR,s}' wide.txt
done | diff -u "$here/loose.log" -
echo "The earlier order 7 and 8 totals agree with the six-unit setting."
python3 -B "$here/verify_angles.py" "$out" | diff -u "$here/angles.log" -
echo "All 1,667 comparisons passed, covering 12,071,207 unquotiented gap and direction tables."
