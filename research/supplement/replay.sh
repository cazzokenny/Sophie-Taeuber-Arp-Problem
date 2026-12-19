#!/usr/bin/env bash
# Run from a checkout with the Lean toolchain pinned in verification/src.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
core="$here/../verification"
if [[ ${1:-} != --lake ]]; then
    cd "$core/src"
    lake build Plus.GridDisk Plus.FiveMod Plus.StepLawUnits
    exec lake env bash "$here/replay.sh" --lake
fi
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:-}"
while IFS= read -r rel; do
    name=$(basename "$rel" .lean)
    (cd "$core/$(dirname "$rel")" && lean -j1 -o "$work/$name.olean" "./$name.lean")
done <"$here/deps.txt"
cd "$here"
: > "$work/proof.log"
while IFS= read -r name; do
    echo "Checking $name" >&2
    lean -j1 -o "$work/$name.olean" "./$name.lean" >> "$work/proof.log" 2>&1 || { tail -30 "$work/proof.log"; exit 1; }
    leanchecker --verbose "$name" >> "$work/proof.log" 2>&1 || { tail -30 "$work/proof.log"; exit 1; }
done <modules.txt
diff -u proof.log "$work/proof.log"
echo 'Replayed the supplemental modules and compared the transcript.'
