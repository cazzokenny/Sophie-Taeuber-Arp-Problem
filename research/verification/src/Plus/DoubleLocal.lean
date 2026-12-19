import Plus.Separated
import Plus.Pole
open Poly Peel Contact
namespace Fork
set_option maxHeartbeats 1600000
/-- At most a simple pole, with integrality at three. -/
def soft (q : Nat) (x : Rat) := O q (q*x) ∧ (q=3 → O q x)
variable {q : Nat} {x y z : Rat}

theorem mild (a : O q x) : soft q x := ⟨(O.natural _ _).mul a,fun _ => a⟩
theorem soft.change (a : soft q x) (w : x=y) : soft q y := w ▸ a
theorem soft.add (a : soft q x) (b : soft q y) : soft q (x+y) :=
  ⟨(a.1.add b.1).change (by grind),fun k => (a.2 k).add (b.2 k)⟩
theorem soft.sub (a : soft q x) (b : soft q y) : soft q (x-y) :=
  ⟨(a.1.sub b.1).change (by grind),fun k => (a.2 k).sub (b.2 k)⟩
theorem soft.mul (a : soft q x) (b : O q y) : soft q (x*y) :=
  ⟨(a.1.mul b).change (by grind),fun k => (a.2 k).mul b⟩

theorem integer (q k : Nat) : O q k := O.natural _ _
theorem num (q k : Nat) : soft q k := mild (integer _ _)
theorem oneO (q : Nat) : O q 1 := by simpa using integer q 1
theorem twoO (q : Nat) : O q 2 := by simpa using integer q 2
theorem threeO (q : Nat) : O q 3 := by simpa using integer q 3
theorem sixO (q : Nat) : O q 6 := by simpa using integer q 6

theorem inv (p : IsPrime q) (b : ¬O q x) : O q (x⁻¹/q) := by
  apply Thin.reciprocal p
  rw [Rat.inv_inv];exact b

theorem inverse (p : IsPrime q) (b : ¬O q x) : O q x⁻¹ := by
  have := Rat.natCast_pos.mpr (show 0<q by have := p.1;omega)
  exact ((inv p b).mul (integer q q)).change (Rat.div_mul_cancel (by grind))

theorem divide (p : IsPrime q) (b : ¬O q x) (u : soft q y) :
    O q (y*x⁻¹) := by
  have w := Rat.natCast_pos.mpr (show 0<q by have := p.1;omega)
  have t := Rat.mul_inv_cancel q (by grind)
  apply (u.1.mul (inv p b)).change
  rw [Rat.div_def]
  calc
    _ = ((q:Rat)*(q:Rat)⁻¹)*(y*x⁻¹) := by grind
    _ = _ := by rw [t];grind

theorem nz (b : ¬O q x) : x≠0 := fun h => b ((O.zero _).change h.symm)
theorem cut (p : IsPrime q) (b : ¬O q x) (h : soft q (x*y)) : O q y := by
  apply (divide p b h).change
  rw [show x*y*x⁻¹=x*x⁻¹*y by grind,Rat.mul_inv_cancel _ (nz b)];grind

theorem cut3 (p : IsPrime q) (b : ¬O q x) (h : soft q (x*y)) (g : q=3) :
    O q (y/3) := by
  have f := (h.2 g).mul (inv p b)
  subst q
  apply f.change
  rw [Rat.natCast_ofNat,Rat.div_def,Rat.div_def]
  calc
    _ = (x*x⁻¹)*(y*(3:Rat)⁻¹) := by grind
    _ = _ := by rw [Rat.mul_inv_cancel _ (nz b)];grind

theorem sq (p : IsPrime q) (h : soft q (x^2)) : O q x := by
  by_cases b : O q x
  · exact b
  exact False.elim (noSquaredPole p b h.1)

theorem fixed {k : Nat} (p : IsPrime q) (f : Junction.Free k)
    (i : Int) (e : (k:Rat)*x=3*i) : soft q x := by
  by_cases h : q∣k
  · obtain ⟨a,rfl⟩ := h
    have g : q.Coprime a := by
      apply Junction.cop p
      intro d
      have w := f q (by rw [Nat.pow_two];exact Nat.mul_dvd_mul_left _ d)
      have := p.1;omega
    have l : 0<a := by
      by_cases z : a=0
      · rw [z,Nat.coprime_iff_gcd_eq_one,Nat.gcd_zero_right] at g;have := p.1;omega
      omega
    rw [Rat.natCast_mul] at e
    refine ⟨⟨a,l,g,3*i,by rw [Rat.intCast_mul,Rat.intCast_ofNat];grind⟩,?_⟩
    intro y
    refine ⟨a,l,g,i,?_⟩
    rw [y,Rat.natCast_ofNat] at e;grind
  have l : 0<k := by
    by_cases t : k=0
    · rw [t] at h;simp at h
    omega
  exact mild ⟨k,l,Junction.cop p h,3*i,by rw [Rat.intCast_mul,Rat.intCast_ofNat];grind⟩
end Fork
