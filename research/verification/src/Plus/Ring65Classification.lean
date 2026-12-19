import Plus.Ring65Para
import Plus.Ring65Trap
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

theorem Core.layouts (r : Core s k) : Eight (Layout s k) :=
  r.elim paralayouts traplayouts

theorem layouts (u : Narrow04.Index k) (g : Dissection s k ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (l : 2≤qs.length) (h : qs.length≤5) :
    qs.length=5 ∧ Eight (Layout s k) :=
  ⟨(Weave.unframed u g b j l h).1,(geometry u g b j l h).layouts⟩

theorem needed (u : Narrow04.Index k) (g : Dissection s k ps)
    (h : ¬ Eight (Layout s k)) : NoSmall (hex s) ps := by
  intro qs b j t r
  exact h (layouts u g b j t r).2
#print axioms layouts
#print axioms needed

end Ring65
