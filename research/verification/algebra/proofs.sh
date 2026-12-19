#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$1
test -s "$out/Reduction.olean"
export LEAN_PATH="$out:$LEAN_PATH"
(cd ../linear && lean -j1 -o "$out/Wire.olean" ./Wire.lean)
: > "$out/area.log"
while read -r mod; do
  echo "Checking $mod" >&2
  lean -j1 -o "$out/$mod.olean" "./$mod.lean" > "$out/$mod.log" 2>&1 || { cat "$out/$mod.log";exit 1; }
  leanchecker --verbose "$mod" > "$out/$mod.replay" 2>&1 || { cat "$out/$mod.replay";exit 1; }
  cat "$out/$mod.log" "$out/$mod.replay" >> "$out/area.log"
done <modules.txt
diff -u proof.log "$out/area.log"
lean -j1 AuditArea.lean | diff -u claims.txt -
python3 -B check.py | diff -u counts.log -
echo "Arithmetic proofs, kernel replays, bank and trace checks passed."
bash ../blocks/proofs.sh "$out"
if [[ "$2" = "--all" ]]; then bash run.sh; fi
