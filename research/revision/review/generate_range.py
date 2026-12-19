from pathlib import Path
D=Path(__file__).resolve().parent.parent/'formal'/'Poly'
A=[]
for i in range(24,260,10):
 b=min(260,i+10)
 t='import Poly.Lengths\nnamespace Poly.Lengths\nset_option maxRecDepth 32768\nset_option maxHeartbeats 15000000\n'
 for m in range(i,b):t+=f'theorem ok{m} : test {m} = true := by decide +kernel\n'
 t+=f'theorem range{i} (m : Nat) (l : {i} ≤ m) (h : m < {b}) : test m = true := by\n'
 for m in range(i,b-1):t+=f'  by_cases e{m} : m = {m}\n  · exact e{m}.symm ▸ ok{m}\n'
 t+=f'  have hlast : m = {b-1} := by omega\n  exact hlast.symm ▸ ok{b-1}\nend Poly.Lengths\n'
 (D/'Finite'/f'Block{i}.lean').write_text(t);A.append(i)
t=''.join(f'import Poly.Finite.Block{j}\n' for j in A)
t+='''namespace Poly.Lengths
set_option maxHeartbeats 1200000
theorem finite (m : Nat) (lo : 24 ≤ m) (hi : m < 260) : test m = true := by
'''
for j in A[:-1]:
 t+=f'  by_cases h{j} : m < {j+10}\n  · exact range{j} m (by omega) h{j}\n'
t+='''  exact range254 m (by omega) hi
theorem distinct (m : Nat) (lo : 24 ≤ m) (hi : m < 260) :
    ((lengths m).map (short (3*m+1+m%2))).Pairwise Unequal :=
  test_sound m (finite m lo hi)
#print axioms distinct
end Poly.Lengths
'''
(D/'Range.lean').write_text(t)
