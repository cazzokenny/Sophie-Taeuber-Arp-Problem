import Plus.Work69Sides
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

def Along (p q : Box) (d : D) := p≠q ∧ ∃v,Flanks p q v d

theorem perPair (g : Division (hex s) ps) (m : p∈ps) (n : q∈ps) :
    tot dirs (fun d => tag (Along p q d))=tag (Neighbors p q) := by
  rw [once ds _ (by
    rintro i _ j _ ⟨u,v,h⟩ ⟨_,w,t⟩
    exact (uniqueLine g m n u h t).1.symm)]
  apply congrArg tag
  apply propext
  constructor
  · rintro ⟨d,_,f,v,t⟩;exact ⟨f,v,d,t⟩
  rintro ⟨f,v,d,t⟩;exact ⟨d,allD d,f,v,t⟩

theorem perSide (g : Division (hex s) ps) (m : p∈ps) (h : Inner s p) (d : D) :
    tag (0<length p d) ≤ tot ps (fun q => tag (Along p q d)) := by
  by_cases b : 0<length p d
  · rw [yes b]
    have u := begins (g.ok _ m) b
    obtain ⟨q,n,f⟩ := g.get (h _ _ u)
    exact someTag n ⟨fun t => u.2 (t.symm ▸ f),_,u.1,f⟩
  rw [no b,←zeroTot ps]
  apply minTot;intro q _;exact (boundsTag _).1

theorem degreeSides (g : Division (hex s) ps) (m : p∈ps) (h : Inner s p) :
    sides p ≤ degree ps p := by
  have w : sides p ≤ tot dirs (fun d => tot ps (fun q => tag (Along p q d))) :=
    minTot fun d _ => perSide g m h d
  rw [swapTot,changeTot (fun _ n => perPair g m n)] at w
  exact w

theorem innerDegree (u : Floor69.Range k) (g : Dissection s k ps)
    (m : p∈ps) (h : Inner s p) : 4≤degree ps p :=
  Int.le_trans (atLeastFour u g m) (degreeSides (inputGrid (Join20.equalOfPerfect g)).1 m h)

#print axioms innerDegree

end Dual69
