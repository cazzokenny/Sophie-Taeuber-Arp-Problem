import Plus.RectExtremal
open Contact Poly Peel
namespace Rect
set_option maxHeartbeats 1050000
variable {p n m i : Nat} {x y z w : Rat} {e : Box} {ts : List Box}
theorem invert (a : x≠0) (b : y≠0) : (x*y)⁻¹=x⁻¹*y⁻¹ := by
  have eq : x*y*(x⁻¹*y⁻¹)=1 := by
    rw [show x*y*(x⁻¹*y⁻¹)=(x*x⁻¹)*(y*y⁻¹) by grind,Rat.mul_inv_cancel _ a,Rat.mul_inv_cancel _ b];grind
  have nz : x*y≠0 := by intro k;rw [k] at eq;grind
  calc
    _ = (x*y)⁻¹*(x*y*(x⁻¹*y⁻¹)) := by rw [eq];grind
    _ = (x*y*(x*y)⁻¹)*(x⁻¹*y⁻¹) := by grind
    _ = _ := by rw [Rat.mul_inv_cancel _ nz];grind
theorem small.times (h : small p x y) (l : small p z w) (b : y≠0) (a : w≠0) :
    small p (x*z) (y*w) := by
  apply O.change (O.mul h l)
  rw [invert b a];grind

theorem invNat (g : p.Coprime i) (h : 0<i) : O p (i:Rat)⁻¹ := by
  exact ⟨i,h,g,1,by rw [Rat.inv_mul_cancel _ (by have := Rat.natCast_pos.mpr h;grind)];decide⟩
theorem less (p1 : IsPrime p) (a : 0<i) (b : i<p) : O p (i:Rat)⁻¹ :=
  invNat (Junction.cop p1 (Junction.nondiv a b)) a
theorem factorialUnit (p1 : IsPrime p) (a : n<p) : O p (fact n:Rat)⁻¹ := by
  induction n with
  | zero => exact (one p).change (by decide +kernel)
  | succ n ih =>
    have h := Rat.natCast_pos.mpr (show 0<n+1 by omega)
    have j := Rat.natCast_pos.mpr (factPos n)
    rw [fact,Rat.natCast_mul,invert (by grind) (by grind)]
    exact (less p1 (by omega) a).mul (ih (by omega))

theorem factnz (n : Nat) : (fact n:Rat)≠0 := by have := Rat.natCast_pos.mpr (factPos n);grind

theorem smallerFact (p : Nat) (h : m≤n) : small p (fact n:Rat) (fact m:Rat) := by
  have k := productFact m (n-m)
  rw [show m+(n-m)=n by omega] at k
  unfold small;rw [←k,Rat.natCast_mul,Rat.mul_assoc,Rat.mul_inv_cancel _ (factnz m),Rat.mul_one]
  exact O.natural _ _

theorem Square.punit (h : Square n ts) (he : e∈ts) (pr : IsPrime p) (l : n<p) :
    O p e.h ∧ O p e.w⁻¹ := by
  have q := h.localDen (skip:=false) pr (by simp) he
  change O p (↑(fact n)*e.h) at q
  have f : O p e.h := by
    apply ((factorialUnit pr l).mul q).change
    rw [←Rat.mul_assoc,Rat.inv_mul_cancel _ (factnz _),Rat.one_mul]
  refine ⟨f,?_⟩
  have z := h.unit e he
  apply ((O.natural p n).mul f).change
  calc
    _ = n*e.h*(e.w*e.w⁻¹) := by rw [Rat.mul_inv_cancel _ (Box.nz (h.correct _ he))];grind
    _ = (n*e.w*e.h)*e.w⁻¹ := by grind
    _ = _ := by rw [z];grind
end Rect
