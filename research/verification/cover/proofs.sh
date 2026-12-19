#!/usr/bin/env bash
# Run by the disk verification script after the arithmetic layer.
set -euo pipefail
cd "$(dirname "$0")"
out=$1
test -f "$out/NodeFloor.olean"
export LEAN_PATH="$out:$LEAN_PATH"
: > "$out/cover.log"
while read -r mod; do
  echo "Checking $mod" >&2
  lean -j1 -o "$out/$mod.olean" "./$mod.lean" > "$out/$mod.log" 2>&1 || { cat "$out/$mod.log";exit 1; }
  leanchecker --verbose "$mod" > "$out/$mod.replay" 2>&1 || { cat "$out/$mod.replay";exit 1; }
  cat "$out/$mod.log" "$out/$mod.replay" >> "$out/cover.log"
done <modules.txt
diff -u proof.log "$out/cover.log"
lean -j1 AuditCover.lean | diff -u claims.txt -
python3 -B check.py | diff -u counts.log -
echo "Covering, rigidity, symmetries and kernel replay verified."
if [[ "$2" = "--all" ]]; then bash runKeys.sh; fi
bash ../algebra/proofs.sh "$out" "$2"
