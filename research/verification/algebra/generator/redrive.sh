#!/usr/bin/env bash
# Optional historical provenance check. The standard proof and arithmetic
# verification use the certificates already supplied in algebra/.
set -euo pipefail
src=$(realpath "${1:?Pass the private Minimum-Nine-proof.zip}")
here=$(cd "$(dirname "$0")" && pwd)
dest=$(mktemp -d)
trap 'rm -rf -- "$dest"' EXIT
cd "$dest"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
jobs=${AREA_JOBS:-4}
echo "57c88d3ca248e1fedabd2ccbacb66dabf699fd2b67f0a7ae1af7c4c633fc9a75  $src" | sha256sum -c -
mkdir -p v97/orig
ln -s "$here/../.." verification
python3 -m zipfile -e "$src" v97
(cd v97/Minimum-Nine && sha256sum -c --quiet SHA256SUMS)
cp "$here"/{run_catalogue,uni,accelerate}.py v97/Minimum-Nine/
cp "$here"/{match,emit,gaps,locks,encode}.py v97/
for name in uni fastgen; do
  g++ -std=c++17 -fopenmp -O3 "$here/$name.cpp" -lgmpxx -lgmp -o "v97/$name"
done
(
  cd v97/Minimum-Nine
  python3 run_catalogue.py ../rows -j "$jobs"
  python3 uni.py ../rows ../uni -j "$jobs"
  python3 accelerate.py ../rows ../fastgen -j "$jobs"
)
python3 v97/encode.py accepted
xz -dc "$here/../systems.xz" | cmp - v97/accepted.data
python3 v97/match.py
printf '%s\n' 75 76 77 85 86 87 88 | xargs -P "$jobs" -n1 python3 v97/emit.py
for k in 7 8;do
  cat v97/bridge${k}? | cmp - <(xz -dc "$here/../traces$k.xz")
done
python3 v97/locks.py >v97/twins
python3 - <<'PY'
import ast
from pathlib import Path as P
a=P('verification/algebra')
fixed=(a/'fixed.txt').read_text().splitlines()
lines=P('v97/twins').read_text().splitlines()
assert len(lines)==22
for i,s in enumerate(lines):
    assert s.startswith(fixed[i]+' ')
    f=(a/f'Strict{i:02d}.lean').read_text()
    tape=ast.literal_eval(f.split('def data : Tape := ')[1].split(']')[0]+']')
    assert tape==list(map(int,s.split()[6:]))
print('PASS. Systems, traces and equality witnesses regenerated.')
PY
