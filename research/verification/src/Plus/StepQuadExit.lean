import Plus.StepQuadOrigin
import Plus.StepQuadOrient
import Plus.StepArmForkCut
open Poly HalfNet Junction Peel Arm05
namespace Quad05
open HalfNet.D
set_option maxHeartbeats 3000000
variable {ps : List Box} {v w u : V} {P p q r : Box} {d e : D}

variable {s x y : Int} {k : Nat}

theorem noStar (b : Web (tile x y 0) ps) (side : ¬Side ps x y) (diag : ¬Slant ps x y)
    (no : ¬Fork ps x y) (l : Deep (tile x y 0) v) : ¬star (runs ps v) := by
  simp only [Deep,tile,V.z] at l
  have inner : Inner x y v := by unfold Inner;omega
  rintro (⟨f,g⟩|⟨f,g⟩|⟨f,g⟩|h|h)
  · apply side;right;refine ⟨v.y,by omega,by omega,?_⟩
    intro p m
    have a := f p m;have c := g p m;have t := b.ok _ m
    simp only [stopAt,V.z,Box.ok] at a c t;omega
  · apply side;left;refine ⟨v.x,by omega,by omega,?_⟩
    intro p m
    have a := f p m;have c := g p m;have t := b.ok _ m
    simp only [stopAt,V.z,Box.ok] at a c t;omega
  · apply diag;refine ⟨v.x+v.y,by omega,by omega,?_⟩
    intro p m
    have a := f p m;have c := g p m;have t := b.ok _ m
    simp only [stopAt,V.z,Box.ok] at a c t;omega
  · exact no ⟨v,inner,.inl h⟩
  exact no ⟨v,inner,.inr h⟩

/-- Topology is obtained directly from cell coverage and tight supports. -/
theorem smallBox (g : Few.Part s k (tile x y 0) ps) (a : 0<s) (k0 : 0<k)
    (n : 2≤ps.length) (m : ps.length≤4)
    (ns : ∀ p∈ps,∀ u : Int,p.area≠u^2) :
    Side ps x y ∨ Slant ps x y ∨ Fork ps x y := by
  by_cases side : Side ps x y
  · exact .inl side
  by_cases diag : Slant ps x y
  · exact .inr (.inl diag)
  right;right
  have b := webOf g
  have o := g.valid
  simp only [tile,Box.ok] at o
  obtain ⟨v,l⟩ := origin b (by omega) (by omega) (fun _ h => proper g a n h) side diag
  obtain ⟨u,d,e⟩ := forceStar g a k0 (by simp only [Few.Central,tile];omega) m ns l
  exact Classical.byContradiction (fun no => noStar b side diag no d e)

theorem noSquare (g : Few.Part s k P ps) (hp : IsPrime k) (l : 11≤k) (a : 0<s)
    (p : Box) (m : p∈ps) (u : Int) : p.area≠u^2 := by
  intro j
  have e := g.areas _ m
  simp only [weight,j,Int.natCast_one,Int.mul_one] at e
  by_cases z : 0<u
  · exact noTriangleMass (n:=1) hp l z a (by decide) (by omega) (by grind)
  by_cases d : u=0
  · have := Int.mul_pos a a
    rw [d] at e;grind
  exact noTriangleMass (n:=1) (t:=-u) hp l (by omega) a (by decide) (by omega) (by grind)
#print axioms smallBox

end Quad05
