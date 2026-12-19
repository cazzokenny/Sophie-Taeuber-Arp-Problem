#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$1
test -s "$out/Remainder.olean"
export LEAN_PATH="$out:$LEAN_PATH"
: > "$out/blocks.log"
while read -r mod; do
  echo "Checking $mod" >&2
  lean -j1 -o "$out/$mod.olean" "./$mod.lean" > "$out/$mod.log" 2>&1 || { cat "$out/$mod.log";exit 1; }
  leanchecker --verbose "$mod" > "$out/$mod.replay" 2>&1 || { cat "$out/$mod.replay";exit 1; }
  cat "$out/$mod.log" "$out/$mod.replay" >> "$out/blocks.log"
done <modules.txt
diff -u proof.log "$out/blocks.log"
lean -j1 AuditBlocks.lean | diff -u claims.txt -
python3 -B check.py | diff -u counts.log -
python3 -B rebuild.py | diff -u rebuilt.log -
tmp=$(mktemp)
tmpplans=$(mktemp)
trap 'rm -f -- "$tmp" "$tmpplans"' EXIT
xz -dc ../algebra/systems.xz >"$tmp"
lean -j1 --run RunArchive.lean "$tmp" | diff -u records.log -
python3 -B pending.py >"$tmpplans"
lean -j1 --run RunSeven.lean "$tmp" "$tmpplans" | diff -u proposals.log -
echo "Verified the smaller systems, the two arithmetic banks and their residual lists."
bash ../seven/proofs.sh "$out"
