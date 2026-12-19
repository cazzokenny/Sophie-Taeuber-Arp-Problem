import Plus.StepSelResult
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


namespace Arch

theorem lowerInv {x y r e : Rat} (p : 0<r) (t : 0<e)
    (l : ¬Near x 0 r) (k : ¬Near y 0 r) (h : Near x y (r*r*e)) :
    Near (1/x) (1/y) e := by
  have n : x≠0 := by intro z;apply l;unfold Near;grind
  have m : y≠0 := by intro z;apply k;unfold Near;grind
  apply Classical.byContradiction;intro w
  have v : ¬Near (1/x-1/y) 0 e := by unfold Near at *;grind
  have g := gap (Rat.mul_pos p p) t (gap p p l k) v
  have u := Rat.div_mul_cancel (a:=1) n
  have z := Rat.div_mul_cancel (a:=1) m
  rw [show x*y*(1/x-1/y)=y-x by grind] at g
  unfold Near at g h;grind

theorem invertible {x : Complete} (h : x≠0) : UnitV x := by
  obtain ⟨f,rfl⟩ := rep x
  obtain ⟨r,N,l,w⟩ := away h
  let g (n : Nat) := 1/f.val n
  have c : Towards g g := by
    intro e t
    obtain ⟨M,a⟩ := f.cauchy _ (Rat.mul_pos (Rat.mul_pos l l) t)
    exact ⟨M+N,fun i j u v => lowerInv l t (w i (by omega)) (w j (by omega))
      (a _ _ (by omega) (by omega))⟩
  refine ⟨real ⟨g,c⟩,?_⟩
  rw [mul]
  change real _=scalar 1
  apply eq.mpr
  intro e t
  refine ⟨N,fun i _ u _ => ?_⟩
  have a : f.val i≠0 := by intro z;apply w i u;unfold Near;grind
  change Near (f.val i*(1/f.val i)) 1 e
  have := Rat.div_mul_cancel (a:=1) a
  unfold Near;grind

/-- Passing to the fraction field has introduced no new elements. -/
theorem allReals (y : Real) : ∃ f : Sequence,Frac.incl (real f)=y := by
  obtain ⟨a,b,k,e⟩ := Frac.denom y
  obtain ⟨v,g⟩ := invertible k
  obtain ⟨t,h⟩ := rep (a*v)
  refine ⟨t,?_⟩
  have w := congrArg Frac.incl g
  rw [Frac.incM,Frac.incO] at w
  rw [←h,Frac.incM,←e];grind
end Arch
end Sel05
