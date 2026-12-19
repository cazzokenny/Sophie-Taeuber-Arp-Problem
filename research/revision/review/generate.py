"""Translate vertex records to six integral supports. No geometric test is trusted here."""
from pathlib import Path
import json
root=Path(__file__).resolve().parent
dst=root.parent/'formal'/'Poly'
def box(T):
 return [v for r in zip(*[(a,b,a+b) for a,b in T]) for v in (min(r),max(r))]
def q(T):return '⟨'+','.join(map(str,box(T)))+'⟩'
def gen(f):
 d=json.loads(f.read_text()); l=d['side']; k=d['den']; n=d['name']; p=d['cells']
 s='def t'+n+' : List Box := [\n  '+',\n  '.join(map(q,p))+']\n'
 if d['mode']=='perfect':
  s+=f'''theorem cert{n} : Perfect {l} {k} t{n} :=
  fromCert (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms cert{n}
'''
 return s
hdr='import Poly.Cells\nnamespace Poly\nset_option maxHeartbeats 6000000\nset_option maxRecDepth 16384\n'
inputs=sorted((root/'input').glob('*.json'))
for n in ['Prime73','Nine4788','Side','Count12','Count14','Count16','Count18','Count24','Count27','Count48','Count75']:
 files=[f for f in inputs if f.stem.startswith(n)]
 t=hdr+'\n'.join(map(gen,files))
 if n=='Side':
  names=', '.join('t'+f.stem for f in files)
  t+=f'''def layouts : List (List Box) := [{names}]
theorem twelve : layouts.length = 12 ∧ (layouts.map layoutKey).Nodup ∧
    ∀ ps ∈ layouts, Perfect 504 9 ps := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  simp only [layouts, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, {', '.join('cert'+f.stem for f in files)}]
#print axioms twelve
'''
 if n=='Prime73':
  t+='''theorem prime73 : 1 < (73 : Nat) ∧ ∀ d ∈ List.range 73, 1 < d → 73 % d ≠ 0 := by decide +kernel
theorem primeWitness : ∃ (s : Int) (ps : List Box), Perfect s 73 ps :=
  ⟨_, _, certPrime73⟩
#print axioms primeWitness
'''
 (dst/(n+'.lean')).write_text(t+'end Poly\n')
