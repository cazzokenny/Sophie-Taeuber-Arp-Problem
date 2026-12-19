"""Generate proposals for the 160 residual order-seven keys.
With no arguments, write the checker's input. With a key, emit its Lean source.
No result is imported from these files by the proof modules."""
from pathlib import Path
import ast, sys
from rebuild import records,plan
if not __debug__:raise SystemExit('Use Python without optimization')
d=Path(__file__).resolve().parent
keys=ast.literal_eval((d/'Residue7.lean').read_text().split('def list0 : List Nat := ')[1].splitlines()[0])
assert keys==sorted(set(keys)) and len(keys)==160

def emit(i,w,p):
    print(f"""import PackedHorner
open Sparse97 Pack104
namespace Proposals.Seven{i}
set_option maxHeartbeats 1800000000
set_option maxRecDepth 131072
def record : List Int := {w}
def instructions : Plan := {p}
theorem checked : (parseEntry record).any (fun e => Pack104.check e instructions) = true :=
  by decide +kernel
#print axioms checked
end Proposals.Seven{i}""")

def serialize(i,p):
    layout,seeds,rules,stages=ast.literal_eval(p.replace('⟨','(').replace('⟩',')'))
    print(i,*layout,len(seeds),len(rules),len(stages))
    for j,F in seeds:print(j,*F)
    for row,a,source,F in rules:print(*row,a,*source,*F)
    for num,d,a,g,mix in stages:print(*num,d,a,g,*mix)

def main():
    if len(sys.argv)>2:raise SystemExit('Expected at most one key')
    target=keys if len(sys.argv)==1 else [int(sys.argv[1])]
    assert all(i in keys for i in target)
    seen=[]
    for i,tag,kind,w in records():
        if i>target[-1]:break
        if i not in target:continue
        assert tag.startswith('7_') and kind=='mat'
        (serialize(i,plan(w)) if len(target)>1 else emit(i,w,plan(w)))
        seen.append(i)
    assert seen==target
if __name__=='__main__':main()
