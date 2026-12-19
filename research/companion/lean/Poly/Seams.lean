import Std
open Std Lean.Grind
namespace Seam
variable {R : Type} [CommRing R]
theorem rationalY (a b u v r A : R) (ha : ∀ z, a*z = 0 → z=0)
    (h : a*b=3*A) (f : (a-u)*v=A) (g : 2*u*v+u^2=2*A) (w : u=a*r) :
    3*a^2*r^2*(1-r)=2*a*b*(1-2*r) := by
  have t : 3*u^2*(a-u) = 2*a*b*(a-2*u) := by grind
  rw [w] at t
  have k : a * (3*a^2*r^2*(1-r)-2*a*b*(1-2*r)) = 0 := by grind
  have m := ha _ k
  grind
theorem seamIdentity (a b w z : R) (x : a*w=1) (y : b*z=1) :
   a*b*((a-b)*(w-z)) = -(a-b)^2 := by grind
def parallelHistory (a b t : R) (reverseFirst : Bool) :=
  if reverseFirst then (a+b-(a+b-t),a+b-t) else (t,a+b-t)
theorem parallelSame (a b t : R) :
    parallelHistory a b t true = parallelHistory a b t false := by
  simp [parallelHistory]
  <;> grind
#print axioms parallelSame
theorem finiteExceptions :
   let f : Int → Int → Int → Int → Prop :=
     fun m n a b => 2*(n-2*m)*n^2*b=3*m^2*(n-m)*a
   f 3 7 49 54 ∧ f 3 2 32 27 ∧ f 3 1 5 27 ∧ f (-3) 2 64 135 ∧
   64*13 < 9*135 ∧ 5*13 < 9*27 := by decide +kernel
theorem stripClass (p m : Int) (h : 13 ≤ p) (e : 3*m+1=p ∨ 3*m+2=p) :
    6*p ≤ 7*(3*m) ∧ 4 ≤ m := by omega
theorem mod4cut (r s same both k : Int)
    (a : same+both+2*r = 4*k) (b : 4 ∣ (same-both+2*s))
    : 2 ∣ (r+s+same) := by omega
#print axioms rationalY
#print axioms finiteExceptions
#print axioms seamIdentity
#print axioms stripClass
#print axioms mod4cut
end Seam
