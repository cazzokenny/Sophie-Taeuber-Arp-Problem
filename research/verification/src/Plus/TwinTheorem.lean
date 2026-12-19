import Plus.TwinSlabs
open Poly Poly.Edge Contact Fork
namespace Two20
set_option maxHeartbeats 3400000
set_option linter.unusedSectionVars false
variable {p : Nat} {x y z a b c d : Rat}

variable {s : Int} {ps : List Box} {q C D : Box} {i : Axis}

/-- The unsigned difference, measured in units of the side of the frame. -/
def imbalance (s : Int) (q : Box) := if 0≤delta s q then delta s q else -delta s q

theorem regularHalf (l : Large p) (u : O p (delta s q)) : mildFigure p (tile s q) := by
  intro i
  have v : O p (2*(tile s q i).v) := by
    rw [difference];split
    · exact u.neg
    exact u
  apply (v.mul (l.integralInv l.two)).change
  rw [show 2*(tile s q i).v*(2:Rat)⁻¹=2*(2:Rat)⁻¹*(tile s q i).v by grind,
    Rat.mul_inv_cancel _ (by decide)];grind

theorem opposite (g : EqualGrid s p ps) (e : exceptions ps=[C,D]) :
    delta s D= -delta s C := by
  have a := (threeCounts g 0).1
  rw [e] at a;simp only [agg] at a
  have k : lengthDiff D= -lengthDiff C := by omega
  unfold delta;rw [k,Rat.intCast_neg];grind

theorem notIntegral (l : Large p) (g : EqualGrid s p ps) (e : exceptions ps=[C,D]) :
    ¬O p (delta s C) := by
  have f : C∈ps := (List.mem_filter.mp (show C∈exceptions ps by rw [e];simp)).1
  have h : D∈ps := (List.mem_filter.mp (show D∈exceptions ps by rw [e];simp)).1
  intro a
  have b := a.neg.change (opposite g e).symm
  exact obstruction l (goodTile g f) (goodTile g h) (gridBalance g e)
    (regularHalf l a) (regularHalf l b)

/-- Study 20, Theorem A. This includes point supports and repeated pieces. -/
theorem denominator (hp : IsPrime p) (lp : 7≤p) (g : EqualGrid s p ps)
    (e : exceptions ps=[C,D]) : imbalance s C=imbalance s D ∧
    0<imbalance s C ∧ ¬O p (imbalance s C) ∧ p ∣ (imbalance s C).den := by
  have b := notIntegral ⟨hp,lp⟩ g e
  have t : ¬O p (imbalance s C) := by
    unfold imbalance;split
    · exact b
    intro u;exact b (u.neg.change (by grind))
  have h := Fork.nz b
  refine ⟨?_,?_,t,?_⟩
  · unfold imbalance;rw [opposite g e];split <;> split <;> grind
  · unfold imbalance;split <;> grind
  by_cases a : p ∣ (imbalance s C).den
  · exact a
  exact False.elim (t ⟨_,(imbalance s C).den_pos,Junction.cop hp a,_,O.reduced _⟩)
end Two20
