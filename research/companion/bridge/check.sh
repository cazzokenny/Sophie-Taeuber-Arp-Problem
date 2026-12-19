#!/bin/sh
set -eu
cd "$(dirname "$0")"
proj=${1:-../../revision/formal}
proj=$(cd "$proj" && pwd)
# The two volume projects share the name Poly. Use only the main volume.
if ! test -f "$proj/.lake/build/lib/lean/Poly/Tail.olean"; then
 (cd "$proj" && lake build Poly.Tail)
fi
w=$(mktemp -d)
trap 'rm -rf -- "$w"' EXIT
export LEAN_PATH="$w:$proj/.lake/build/lib/lean"
lean -o "$w/Separation.olean" Separation.lean
leanchecker --verbose Separation
echo 'Passed Separation'
