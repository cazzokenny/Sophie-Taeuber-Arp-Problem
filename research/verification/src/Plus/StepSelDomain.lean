import Plus.StepSelDigits
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1200000

class Domain (R : Type) [CommRing R] : Prop where
  inj : ∀ {a b : Int}, (a:R)=(b:R) → a=b
  prod : ∀ {x y : R}, x≠0 → y≠0 → x*y≠0

namespace Z
variable {q : Nat} [Place q] {x y : Z q}

theorem pair (u : x.res 1≠0) (v : y.res 1≠0) : x*y≠0 := by
  have w := unitMul Place.prime (mt (unitTest x).mpr u) (mt (unitTest y).mpr v)
  intro k
  have t := (valM x y 1).symm
  unfold Cong at t
  rw [k,valZero,Int.sub_zero,M,Int.pow_one] at t
  exact w t

instance : Domain (Z q) where
  inj := castInj
  prod := by
    intro x y a b h
    obtain ⟨k,u,rfl,s⟩ := first x a
    obtain ⟨l,v,rfl,t⟩ := first y b
    exact pair s t (discard (k:=l) (discard (k:=k) (by grind)))
end Z
section
variable {R : Type} [CommRing R] [Domain R] {a b c : R}

theorem oneNZ (R : Type) [CommRing R] [Domain R] : (1:R)≠0 := by
  intro h
  have e : ((1:Int):R)=((0:Int):R) := by grind
  exact (by decide : (1:Int)≠0) (Domain.inj e)

theorem noZero (e : a*b=0) : a=0 ∨ b=0 := by
  by_cases u : a=0
  · exact .inl u
  exact .inr (Classical.byContradiction (fun v => Domain.prod u v e))

theorem cancel (w : a≠0) (e : a*b=a*c) : b=c := by
  have h := (noZero (show a*(b-c)=0 by grind)).resolve_left w
  grind
end
end Sel05
