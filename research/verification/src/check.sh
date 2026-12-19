#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
lake build Plus
if [ "${1:-}" = "--all" ]; then
  modules=$(find Poly Plus -type f -name '*.lean' |sed 's/\.lean$//;s@/@.@g'|LC_ALL=C sort)
else
  modules=$(find Plus -type f -name '*.lean' |sed 's/\.lean$//;s@/@.@g'|LC_ALL=C sort)
fi
for module in $modules; do
 lake env leanchecker --verbose "$module"
 echo "Passed $module"
done
