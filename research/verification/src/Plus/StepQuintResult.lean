import Plus.StepQuintTree3
open Poly Junction Peel Few HalfNet
namespace Quint05
set_option maxHeartbeats 3000000
variable {s : Int} {a b c d e p q : Box}

open Net45 Arm05
variable {ps qs : List Box} {cs : List Graph}

theorem noBox {w : Int} (z : 0<s) (W : 17*w=15*s)
    (g : Part s 17 (tile w s 0) ps) (n : ps.length=5) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := corners z W g n
  exact branch1795 h

theorem noFive (z : 0<s) : ¬Residue s 17 5 := by
  rintro ⟨w,h,xs,d,g,n,_⟩
  have t : 17*w=15*s ∧ h=s := by simpa using d
  rw [t.2] at g
  exact noBox z t.1 g n

/-- Study 05.18. The dissection alone rules out a full Y. -/
theorem noSeventeenY (g : Dissection s 17 ps) : ¬ContainsY s ps :=
  fun y => noFive g.side (Quad05.seventeenOnlyFive g y)

theorem seventeenCycle (g : Dissection s 17 ps) (b : Division (hex s) qs)
    (j : Joins ps qs) (d : Drawing s qs cs) (l : 2≤qs.length) (f : qs.length≤5) :
    qs.length=5 ∧ ∃c,cs=[c] ∧ Cycle4 c :=
  (Quad05.seventeenCycle g b j d l f).resolve_left (noFive g.side)
#print axioms noBox
#print axioms noSeventeenY
#print axioms seventeenCycle

end Quint05
