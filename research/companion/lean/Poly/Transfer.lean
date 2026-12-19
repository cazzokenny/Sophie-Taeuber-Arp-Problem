import Std
open Std Lean.Grind
namespace Transfer
variable {R : Type} [CommRing R]
theorem row (B D b d c z a : R) (x : 2*B*D=2*a+c^2)
    (y : 2*b*d=2*a+z^2) (h : d=D-c) :
    2*(b-B)*d=c*(2*B-c)+z^2 := by grind
theorem twoCorners (a w C u v : R) (H : 2*w*C=2*a+u^2+v^2) :
    (w+C)^2 - (w-C)^2 - 2*(u^2+v^2)=4*a := by grind
theorem quarticImpossible (u v : R) :
    u^2+v^2+(u-v)^2-2*v*(u-v)=u^2+(2*v-u)^2 ∧
    u^2+v^2+(u-v)^2+2*v*(u-v)=u^2+u^2 := by grind
theorem rowLeading (n d : Int) (nn : 2 ≤ n) (dd : 0 < d)
    (h : (n-1)*d*(d-1)=n*d^2) : False := by
  have he : (n-1)*d+d^2=0 := by grind
  have hp : 0 < (n-1)*d := Int.mul_pos (by omega) dd
  have hp' : 0 < d^2 := by rw [Int.pow_succ,Int.pow_one];exact Int.mul_pos dd dd
  omega
theorem threshold : 18*108^2=209952 ∧ 18*1944^2<10^8 ∧
    12*1944<10^8 ∧ 2*18^2=648 := by decide +kernel
theorem crossings (i j a c d e : Int)
    (a₁ : 0 ≤ a ∧ a ≤ 1) (c₁ : 0 ≤ c ∧ c ≤ 1)
    (d₁ : 0 ≤ d ∧ d ≤ 1) (e₁ : 0 ≤ e ∧ e ≤ 1)
    (x : i+j=1+a-e) (y : i+1-j=1+c-d)
    (z : a+c+d+e ≠ 1) :
    a+c+d+e=3 ∧ (i=1 → j=1 → a=1 ∧ c=1 ∧ d=1 ∧ e=0) := by omega
theorem cliqueCount (m : Int) :
    m*(m-1)-2=(m+1)*(m-2) := by grind
theorem crossedLaws (i j a c d e : Int)
    (x : i+j=1+a-e) (y : i+1-j=1+c-d) :
    a+c+d+e=2*(i+d+e)-1 := by omega
theorem pathAllocation (n s u m : Int)
    (h : 16 ≤ m) (h₁ : 8*u ≤ m) (h₂ : s ≥ m-2-u)
    (h₃ : m ≤ n) : 4*s ≥ 3*m ∧ 4*s+n ≥ 4*m := by omega
theorem orderedSquares (x y z w a : R)
    (u : x^2-y^2=a) (v : y^2-z^2=a) (t : z^2-w^2=a) :
    x^2-w^2=3*a ∧ x^2+z^2=2*y^2 ∧ y^2+w^2=2*z^2 := by grind
#print axioms row
#print axioms twoCorners
#print axioms quarticImpossible
#print axioms rowLeading
#print axioms threshold
#print axioms crossings
#print axioms cliqueCount
#print axioms crossedLaws
#print axioms pathAllocation
#print axioms orderedSquares
end Transfer
