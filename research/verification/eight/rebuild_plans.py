"""Reconstruct the certificate scripts from the polynomial systems and
the proposed row operations. All the scripts are independently checked in Lean."""
from pathlib import Path
import sys
d=Path(__file__).resolve().parent
sys.path.insert(0,str(d.parent/'seven'))
from propose import literal,sourceBases,plan,encode
if not __debug__:raise SystemExit("Run without Python optimization")
straight=reduced=0
for f in sorted(d.glob('*.lean')):
    text=f.read_text()
    if 'namespace Proposals.Eight' in text:
        w,p,quick=literal(f)
        assert quick and plan(w)==p,f.name
        straight+=1
    if 'def batch0 : List Instance' in text:
        for j,z,p in sourceBases(text):
            assert plan(encode(z))==p,(f.name,j)
            reduced+=1
print('Rebuilt',straight,'original and',reduced,'reduced plans.')
print('Total plans',straight+reduced)
