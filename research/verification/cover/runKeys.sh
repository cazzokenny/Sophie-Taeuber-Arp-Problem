#!/usr/bin/env bash
# Run from the same Lake environment as proofs.sh.
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
if [[ $# == 0 ]]; then
  out=$(mktemp -d)
  trap 'rm -rf -- "$out"' EXIT
else
  mkdir -p "$1"
  out=$(cd "$1" && pwd)
fi
export LEAN_PATH="$out:$LEAN_PATH"
base="$root/../src/.lake/build/ir/Plus/GridDisk.c"
test -s "$base"
mods=(Words Patterns LinearForms TableBounds Branches CyclicKey OrderedKey CatalogData Preferred RunKeys)
objects=()
for mod in "${mods[@]}"; do
  directory="$root"
  if [[ -f "../disks/$mod.lean" ]]; then directory="$root/../disks"
  elif [[ -f "../linear/$mod.lean" ]]; then directory="$root/../linear"; fi
  (cd "$directory"; lean -j1 -o "$out/$mod.olean" -c "$out/$mod.c" "$mod.lean" >"$out/compile-$mod.log")
  objects+=("$out/$mod.c")
done
leanc -O3 "$base" "${objects[@]}" -o "$out/read"
for k in 7 8 9; do
  "$out/read" "$k" "../linear/all$k.txt" "../linear/ordered$k.txt" "$out"
done | tee "$out/keys.log"
if [[ $# == 0 ]]; then
  diff -u keys.log "$out/keys.log"
  for f in keys/*; do cmp "$f" "$out/${f##*/}"; done
  (cd ../disks; lean -j1 -o "$out/AngleDriver.olean" -c "$out/AngleDriver.c" AngleDriver.lean)
  leanc -O3 "$base" "$out"/{Words,Patterns,AngleDriver}.c -o "$out/fast"
  old="$root/../audit/original504"
  g++ -std=c++17 -O3 -I"$old" ../disks/reference.cpp -o "$out/before"
  (cd "$out" && python3 -B "$old/disks.py" 7 8 9 >historical.log)
  python3 -B position.py "$out/fast" "$out" | diff -u positions.log -
  python3 -B check.py --derive | diff -u derived.log -
fi
