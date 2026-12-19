#!/usr/bin/env bash
set -euo pipefail
if [[ "${1:-}" = "--inside" ]]; then
  shift
else
  here=$(cd "$(dirname "$0")" && pwd)
  cd "$here/../src"
  exec lake env bash "$here/check.sh" --inside "${1:---proofs}"
fi
cd "$(dirname "$0")"
case "$1" in --all|--proofs|--census) ;; *) exit 2;; esac
if [[ "$1" != "--census" ]]; then
  (
    out=$(mktemp -d)
    trap 'rm -rf -- "$out"' EXIT
    export LEAN_PATH="$out:$LEAN_PATH"
    (cd ../extension && lean -o "$out/FaceCycles.olean" FaceCycles.lean | diff -u face.log -)
    for mod in Words BoundaryRecursion PolygonEnumeration Turning Directions Patterns SearchCompleteness IntegerModel RecordTransfer Reconstruction EndChecks; do
      lean -o "$out/$mod.olean" "$mod.lean" > "$out/$mod.log" || { cat "$out/$mod.log"; exit 1; }
      leanchecker --verbose "$mod" > "$out/$mod.replay" 2>&1 || { cat "$out/$mod.replay";exit 1; }
      cat "$out/$mod.log" "$out/$mod.replay" >> "$out/transcript"
    done
    diff -u proof.log "$out/transcript"
    lean Replay42.lean | diff -u records.log -
    lean Audit.lean | diff -u claims.txt -
    echo "Disk, direction, coordinate and record proofs passed with their dependency checks."
    (cd ../linear && bash proofs.sh "$out" "$1")
  )
fi
if [[ "$1" != "--proofs" ]]; then bash census.sh;fi
if [[ "$1" = "--all" ]]; then (cd ../linear && bash runCensus.sh);fi
