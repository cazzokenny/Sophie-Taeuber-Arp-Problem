#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$1
test -s "$out/FixedTask.olean"
export LEAN_PATH="$out:$LEAN_PATH"
: > "$out/eight.log"
while read -r mod; do
  echo "Checking $mod" >&2
  lean -j1 -o "$out/$mod.olean" "./$mod.lean" > "$out/$mod.log" 2>&1 || { cat "$out/$mod.log"; exit 1; }
  leanchecker --verbose "$mod" > "$out/$mod.replay" 2>&1 || { cat "$out/$mod.replay"; exit 1; }
  cat "$out/$mod.log" "$out/$mod.replay" >> "$out/eight.log"
done <modules.txt
diff -u proof.log "$out/eight.log"
lean -j1 AuditEight.lean | diff -u claims.txt -
lean -j1 WindowControls.lean | diff -u regression.log -
python3 -B check.py | diff -u counts.log -
python3 -B rebuild_plans.py | diff -u rebuilt.log -
tmp=$(mktemp)
trap 'rm -f -- "$tmp"' EXIT
xz -dc ../algebra/systems.xz >"$tmp"
lean -j1 --run WindowArchive.lean "$tmp" | diff -u records.log -
echo "Checked the eight-tile arithmetic extension and the fourteen two-branch tables."
