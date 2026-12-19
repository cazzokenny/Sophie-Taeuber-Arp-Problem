"""Independent residue enumeration for the finite premise of Count15.criterion."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import os
import re

if not __debug__:
    raise SystemExit("Run without -O")
here = Path(__file__).resolve().parent
cpp = here / 'last_cut.cpp'
code = cpp.read_text()
ks = [int(line.split()[1]) for line in (here/'sector15/eight.txt').read_text().splitlines()]
assert list(map(int, re.findall(r'[0-9]+',code.split('weights{')[1].split('}')[0]))) == ks
lean = (here.parent/'src/Plus/NarRows.lean').read_text()
assert [int(k) for k in re.findall(r'⟨([0-9]+),', lean.split('def rows :')[1].split('def Row.depths')[0])] == ks
assert 'def prime : Nat := 119989756886297' in lean
positions = sum(2*(k-2)+2*(k-3) for k in ks)
with TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/'test')
    run(['g++','-std=c++17','-O3','-ftrapv','-fopenmp',str(cpp),'-o',exe],check=True)
    for start in [1800000, 2250000]:
        result = run([exe,str(start)],env={**os.environ,'OMP_NUM_THREADS':'4'},
                     capture_output=True,text=True,check=True)
        print(result.stdout,end='',flush=True)
        assert f'paths 32 positions {positions} conditions {6*positions}' in result.stdout
        assert result.stdout.endswith('survivors 0\nAll six cases excluded at every position.\n')
