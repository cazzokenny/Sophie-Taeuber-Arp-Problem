#!/usr/bin/env bash
# Run after lake build Plus in ../src. No files are written to the source tree.
set -euo pipefail
cd "$(dirname "$0")/../src"
lake env bash -eu -o pipefail -c '
  cd ../extension
  out=$(mktemp -d)
  trap "rm -rf -- \"$out\"" EXIT
  export LEAN_PATH="$out:$LEAN_PATH"
  lean -o "$out/FaceCycles.olean" FaceCycles.lean | diff -u face.log -
  leanchecker --verbose FaceCycles | diff -u replay.log -
  lean Audit.lean | diff -u claims.txt -
'
echo "FaceCycles build, replay, dependency trace and 86 theorem checks passed."
