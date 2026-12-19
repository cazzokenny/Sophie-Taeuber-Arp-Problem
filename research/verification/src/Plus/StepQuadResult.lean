import Plus.StepQuadExit
import Plus.StepArmResult
open Poly HalfNet Junction Peel Arm05
namespace Quad05
open HalfNet.D
set_option maxHeartbeats 3000000
variable {ps : List Box} {v w u : V} {P p q r : Box} {d e : D}

variable {s x y : Int} {k : Nat}

theorem noFour (hp : IsPrime k) (l : 11≤k) (a : 0<s) : ¬Residue s k 4 := by
  rintro ⟨_,_,_,_,g,n,i,j,f⟩
  exact (smallBox g a (by omega) (by omega) (by omega) (noSquare g hp l a)).elim i (fun z => z.elim j f)

/-- The thirteen-tile full-Y exclusion starts at the actual dissection. -/
theorem noThirteenY (g : Dissection s 13 ps) : ¬Net45.ContainsY s ps :=
  fun y => noFour Net45.p13 (by decide) g.side (thirteenY g y)

theorem seventeenOnlyFive (g : Dissection s 17 ps) (y : Net45.ContainsY s ps) :
    Residue s 17 5 :=
  (seventeenY g y).resolve_left (noFour Net45.p17 (by decide) g.side)

open Net45
variable {qs : List Box} {cs : List Graph}

theorem thirteenCycle (g : Dissection s 13 ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (d : Drawing s qs cs)
    (l : 2≤qs.length) (f : qs.length≤5) :
    qs.length=5 ∧ ∃c,cs=[c] ∧ Cycle4 c :=
  (study04 g b j d l f).resolve_left (noFour p13 (by decide) g.side)

theorem seventeenCycle (g : Dissection s 17 ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (d : Drawing s qs cs)
    (l : 2≤qs.length) (f : qs.length≤5) :
    Residue s 17 5 ∨ (qs.length=5 ∧ ∃c,cs=[c] ∧ Cycle4 c) :=
  (study05 g b j d l f).imp_left (fun r => r.resolve_left (noFour p17 (by decide) g.side))
#print axioms noThirteenY
#print axioms seventeenOnlyFive
#print axioms thirteenCycle

end Quad05
