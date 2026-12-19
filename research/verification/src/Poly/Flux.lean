import Std
open Std Lean.Grind
namespace Boundary
variable {R : Type} [CommRing R]
def q (a b c v : R) := a*b + b*c + c*a - v^2
theorem diagonal (a b c v : R) :
   (2*(a+b+c))^2-(b+c+(a+c)-2*(a+b))^2-3*((b+c)-(a+c))^2-3*(2*v)^2 =
    12*q a b c v := by unfold q; grind
theorem polarization (a b c v x y z w : R) (e : q a b c v = q x y z w) :
    q (a+x) (b+y) (c+z) (v+w) - 4*q a b c v =
    -q (a-x) (b-y) (c-z) (v-w) := by unfold q at *; grind
theorem halfTurn (a b c v x y z w : R) :
    -q (a-x) (b-y) (c-z) (v- -w) =
    -q (a-x) (b-y) (c-z) (v-w)+4*v*w := by unfold q; grind
theorem massFactor (a b c v : R) :
    (a+b)*(a+c) = q a b c v + v^2 + a^2 := by unfold q; grind
theorem hermitian (l m n v : R) :
    (m+v)*(l-v)+(m+v)*(n-v)+(l-v)*(n-v) =
      q l m n v - 2*m*v := by unfold q; grind
theorem estimate (b v k u : Int) (ih : 6*u ≤ (b-6)^2)
    (cap : k ≤ 2*b - 6) (sumv : v = k+u) : 6*v ≤ b^2 := by
  have h : (b-6)^2 = b^2-12*b+36 := by grind
  omega
theorem junction (a b : Nat) (h : a+2*b=3) :
    b+3 ≤ 4*a ∧ 16*b+19+32 ≤ 67*a ∧ 8*b+5 ≤ 13*a := by omega
theorem energy (t q p : Nat) :
    96 + 67*(3*t+2*q+p) + (4*t+7*q+13*p) ≤
    22*(6+10*t+7*q+4*p) := by omega
theorem rankCost (r n : Nat) (h : n ≤ 3*r) :
    3*n+6*(3*n)+2*n ≤ 69*r ∧
    29*n+818*(3*n)+2*n ≤ 7455*r ∧
    15*n+168*(3*n)+2*n ≤ 1563*r := by omega
theorem allocation (q k b s e : Nat)
    (h : b ≤ 6+6*q+7*k) (k₁ : 6*s ≤ 8*(24+26*q+29*k))
    (p : Nat) (g : p ≤ q+k+b+s+e) :
    3*p ≤ 114+125*q+140*k+3*e := by omega
theorem residue (p s q k e d err : Nat)
    (h : 3*s ≤ 114+125*q+140*k+3*e) (h₂ : q ≤ e+d+err) (h₃ : p=s+d) :
    3*p ≤ 114+140*k+128*e+128*d+125*err := by omega
theorem rankDiscriminant (y t p : Int) (h : y+t = 2*p-2) (cap : 6*y ≤ t^2) :
    12*p-3 ≤ (t+3)^2 := by grind
theorem traceStep (a D pow curr prev r s : R) (hk : curr=pow+D*r)
    (hk' : s=a*curr-D^2*prev) :
    s=a*pow+D*(a*r-D*prev) := by grind
#print axioms diagonal
#print axioms polarization
#print axioms halfTurn
#print axioms massFactor
#print axioms hermitian
#print axioms estimate
#print axioms junction
#print axioms energy
#print axioms rankCost
#print axioms allocation
#print axioms residue
#print axioms rankDiscriminant
#print axioms traceStep
end Boundary
