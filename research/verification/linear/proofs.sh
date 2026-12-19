#!/usr/bin/env bash
# Called by ../disks/check.sh within lake env.
set -euo pipefail
cd "$(dirname "$0")"
out=$1
test -f "$out/EndChecks.olean"
export LEAN_PATH="$out:$LEAN_PATH"
while read -r mod; do
  echo "Checking $mod" >&2
  lean -j1 -o "$out/$mod.olean" "$mod.lean" > "$out/$mod.log" 2>&1 || { cat "$out/$mod.log";exit 1; }
  leanchecker --verbose "$mod" > "$out/$mod.replay" 2>&1 || { cat "$out/$mod.replay";exit 1; }
  cat "$out/$mod.log" "$out/$mod.replay" >> "$out/arithmetic"
done <modules.txt
diff -u proof.log "$out/arithmetic"
lean -j1 AuditArithmetic.lean | diff -u claims.txt -
echo "All linear and junction proofs, kernel replays and dependency checks passed."
if [[ "$2" = "--all" ]]; then bash runMirrors.sh;fi
bash ../cover/proofs.sh "$out" "$2"
