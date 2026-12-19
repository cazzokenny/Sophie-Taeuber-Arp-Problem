#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$1
test -s "$out/ResidualTask.olean"
export LEAN_PATH="$out:$LEAN_PATH"
: > "$out/seven.log"
while read -r mod; do
  echo "Checking $mod" >&2
  lean -j1 -o "$out/$mod.olean" "./$mod.lean" > "$out/$mod.log" 2>&1 || { cat "$out/$mod.log"; exit 1; }
  leanchecker --verbose "$mod" > "$out/$mod.replay" 2>&1 || { cat "$out/$mod.replay"; exit 1; }
  cat "$out/$mod.log" "$out/$mod.replay" >> "$out/seven.log"
done <modules.txt
diff -u proof.log "$out/seven.log"
lean -j1 AuditSeven.lean | diff -u claims.txt -
lean -j1 RunControls.lean | diff -u regression.log -
python3 -B check.py | diff -u counts.log -
python3 -B propose.py | diff -u rebuilt.log -
tmp=$(mktemp)
trap 'rm -f -- "$tmp"' EXIT
xz -dc ../algebra/systems.xz >"$tmp"
lean -j1 --run RunLookups.lean "$tmp" | diff -u records.log -
echo "Checked every seven-tile arithmetic request and the additional eight-tile systems."
bash ../eight/proofs.sh "$out"
