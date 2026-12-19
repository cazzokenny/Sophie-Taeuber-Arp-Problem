import Plus.StepSelAlgebra
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000

noncomputable abbrev toField {R : Type} [CommRing R] [Domain R]
    (h : ∀ {x : R}, x≠0 → ∃ y,x*y=1) : Field R := by
  classical
  let inv (a : R) := if k : a=0 then (0:R) else Classical.choose (h k)
  have e (a : R) (k : a≠0) : a*inv a=1 := by
    unfold inv;rw [dif_neg k];exact Classical.choose_spec (h k)
  have d (a : R) : inv (inv a)=a := by
    by_cases v : a=0
    · simp [v,inv]
    have s := e a v
    have u : inv a≠0 := fun t => oneNZ R (by grind)
    exact cancel u ((e _ u).trans (by grind))
  have o : inv (1:R)=1 := by have := e _ (oneNZ R);grind
  letI : Inv R := ⟨inv⟩
  letI : Div R := ⟨fun x y => x*inv y⟩
  letI : HPow R Int R :=
    ⟨fun x m => match m with
      | .ofNat n => x^n
      | .negSucc n => inv (x^(n+1))⟩
  exact { (inferInstance : CommRing R) with
    div_eq_mul_inv := fun _ _ => rfl
    zero_ne_one := Ne.symm (oneNZ _)
    inv_zero := by change inv (0:R)=0;simp [inv]
    mul_inv_cancel := fun {a} => e a
    zpow_zero := fun a => Semiring.pow_zero a
    zpow_succ := fun a n => Semiring.pow_succ a n
    zpow_neg := by
      intro a n
      cases n with
      | ofNat n =>
        cases n with
        | zero =>
          change a^(0:Nat)=inv (a^(0:Nat))
          rw [Semiring.pow_zero,o]
        | succ n => rfl
      | negSucc n => exact (d (a^(n+1))).symm }

noncomputable instance {R : Type} [CommRing R] [Domain R] : Field (Frac R) :=
  toField Frac.inverse
abbrev Qp (q : Nat) [Place q] := Frac (Z q)

instance : Domain Rat where
  inj := Rat.intCast_inj.mp
  prod := fun u v e => u ((Curve05.zeroProduct e).resolve_right v)

theorem solveK {K : Type} [Field K] {a : K} (h : a≠0) (b : K) :
    ∃ x, a*x=b := ⟨a⁻¹*b,by have := Field.mul_inv_cancel h;grind⟩
end Sel05
