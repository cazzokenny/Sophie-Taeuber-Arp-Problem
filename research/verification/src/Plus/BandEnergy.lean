import Std
open Std Lean.Grind
namespace Band
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {w C W D u v U V t Q : K}

theorem means (a : 0<w) (b : 0<W) (c : 0<C) (d : 0<D)
    (e : 2*w*C=2+u^2+v^2) (f : 2*W*D=2+U^2+V^2) :
    2*(w+W)*(C+D)≥8+(u+U)^2+(v+V)^2 := by
  have h := congrArg (fun z => z*(2*W*D)) e;dsimp only at h
  rw [show 2*w*C*(2*W*D)=4*w*C*W*D by grind,f] at h
  have l := OrderedRing.sq_nonneg (a:=u*V-v*U)
  have m := OrderedRing.sq_nonneg (a:=u-U)
  have n := OrderedRing.sq_nonneg (a:=v-V)
  have g := OrderedRing.sq_nonneg (a:=w*D-W*C)
  have p := OrderedRing.mul_pos a d;have q := OrderedRing.mul_pos b c
  by_cases z : 2+u*U+v*V≤w*D+W*C
  · grind
  have := OrderedRing.mul_pos (show 0<2+u*U+v*V-(w*D+W*C) by grind)
    (show 0<2+u*U+v*V+(w*D+W*C) by grind)
  grind

theorem margin (a : u^2+v^2≤4*Q) (e : 2+u^2+v^2≤2*w*C)
    (l : t^2≤1) (h : t^2*(1+2*Q)=2*Q) : u^2+v^2≤2*t^2*C*w := by
  have f := OrderedRing.mul_le_mul_of_nonneg_left e (OrderedRing.sq_nonneg (a:=t))
  have g := OrderedRing.mul_le_mul_of_nonneg_left a (show 0≤1-t^2 by grind)
  grind

/-- Two completed squares retain the factor 1-t in the vertical energy.
    X and Z are the two staggered horizontal differences. -/
theorem weighted {F X Y Z : K} (c : 0<C) (l : 0<t)
    (a : u^2+v^2≤2*t^2*C*w) (e : C*F=w*Y+u*X+v*Z) :
    2*(1-t)*w*Y^2-t*C*(X^2+Z^2)≤2*C*Y*F := by
  have b := OrderedRing.mul_le_mul_of_nonneg_left a (OrderedRing.sq_nonneg (a:=Y))
  have s := OrderedRing.sq_nonneg (a:=t*C*X+Y*u)
  have r := OrderedRing.sq_nonneg (a:=t*C*Z+Y*v)
  have h := congrArg (fun z => 2*t*C*Y*z) e;dsimp only at h
  by_cases z : 2*C*Y*F<2*(1-t)*w*Y^2-t*C*(X^2+Z^2)
  · have := OrderedRing.mul_lt_mul_of_pos_left z (OrderedRing.mul_pos l c)
    grind
  grind

theorem twoRows {n r : K} (b : 2≤n) (e : (3*n-2)*r=n*(1+(1+r)^2)) : False := by
  have q := OrderedRing.sq_nonneg (a:=2*n*r+2-n)
  have u := OrderedRing.mul_pos (show 0<n by grind) (show 0<n by grind)
  have t := congrArg (fun z => n*z) e;dsimp only at t;grind

theorem decay {E : Nat → Nat} (n : Nat) (a : 0<E 0)
    (h : ∀ i,i<n → 2*E i≤E (i+1)) : 2^n≤E n := by
  induction n with
  | zero => simpa using a
  | succ n ih =>
    have u := ih (fun i k => h i (by omega))
    have v := h n (by omega);rw [Nat.pow_succ];omega
#print axioms means
#print axioms weighted
#print axioms twoRows
end Band
