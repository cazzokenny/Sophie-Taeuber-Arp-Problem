import Plus.BorderGate
open Poly Poly.Edge Rail20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}

variable (H : Setup p m s k t ps)
include H

/-- Descend by rows, then move from z=k towards the right. A triangle
that was already assigned to a z-strip rules out a crossing strip. -/
theorem topRun {y z : Int} (lo : 0≤y) (hi : y<s) (l : k≤z) (r : z<s) :
    ∃ q∈ps,alongZ q ∧ q.has (below (z-y-1) z) ∧ q.has (above (z-y) z) := by
  have u := short H;have e := levels H
  obtain ⟨q,n,tile⟩ := fill H (c:=below (z-y-1) z)
    (by simp only [hex,Box.has,below];omega) (by simp only [cap,Box.has,below];omega)
  have a := ok H n
  have b := bounds H n
  have h := tile
  simp only [Box.has,below] at h
  rcases regular H n (by omega) with (hx|hz)|hs
  · have v : q.has (above (z-y-1) (z-1)) := by
      simp only [Box.has,above];unfold alongX at hx;omega
    by_cases f : z=k
    · exact False.elim (outside H n v (by simp only [Box.has,above,cap];omega))
    obtain ⟨d,m,w,_,j⟩ := topRun (z:=z-1) lo hi (by omega) (by omega)
    rw [show z-1-y=z-y-1 by omega] at j
    have := tailUnique H n m v j
    subst d;exact False.elim ((separate a).1 hx w)
  · refine ⟨q,n,hz,tile,?_⟩
    unfold alongZ at hz;simp only [Box.has,above];omega
  · have v : q.has (above (z-y-1) z) := by
      simp only [Box.has,above];unfold still at hs;omega
    have f : y+1<s := by simp only [Box.has,above] at v;omega
    obtain ⟨d,m,w,_,j⟩ := topRun (y:=y+1) (by omega) f l r
    rw [show z-(y+1)=z-y-1 by omega] at j
    have := tailUnique H n m v j
    subst d;exact False.elim ((separate a).2 hs (.inr w))
termination_by (s-y+z-k).toNat
decreasing_by all_goals omega

end Border19
