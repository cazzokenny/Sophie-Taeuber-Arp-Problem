import Std
open Std Lean.Grind
namespace Bounds
variable {R : Type} [CommRing R]
theorem excess (l x y z n : R) :
 (2*l+x+z)*(2*l+y+z)-(l+z)^2-3*n*l^2 =
    2*l*(x+y+z)+x*y+y*z+z*x-3*(n-1)*l^2 := by grind
theorem areaTwo (s t a d : R) :
    2*(2*s*t-a^2-d^2)=4*s*t-(a+d)^2-(a-d)^2 := by grind
theorem threeSlots (l m n d : R) :
    2*((l+m)*(l+n)) - l^2 - (l+d)^2 =
    2*((l+d)*m+(l+d)*n+m*n) - 2*d*(l+d+m+n)+d^2 := by grind
theorem fourSplit (p : Int) (m : Int) (k : Int)
    (a : m=2*k+1) (s : Int) (b : s=2*m+4*p) : s%4=2 := by omega
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem roundTrip (p α e r : R) (p0 : 0 < p) (a : 0 ≤ α) (b : α ≤ 1)
    (v : p*(1-α^2)=1) (s : 0 ≤ e) (h : r ≤ e+α*r) :
    r ≤ 2*p*e := by
  have c := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ p by grind)
  have d := OrderedRing.mul_le_mul_of_nonneg_left c a
  have k := OrderedRing.mul_le_mul_of_nonneg_right b (show 0 ≤ p*e from
    OrderedRing.mul_nonneg (by grind) s)
  have w : p*r-p*α^2*r=r := by grind
  have u : p*r-p*α^2*r ≤ p*e+α*(p*e) := by grind
  grind
theorem gap (x y e g : R) (lo : -e ≤ x-y) (hi : x-y ≤ e)
    (z : y = 0 ∨ y ≤ -g ∨ g ≤ y) (u : x+e<g) (v : -x+e<g) : y=0 := by grind
theorem linearCut (u v x y : R) (p : u+v=x+y) (q : u^2+v^2=x^2+y^2)
    (a : u ≤ v) (b : x ≤ y) : u=x ∧ v=y := by
  have h : (v-u)^2=(y-x)^2 := by grind
  have he : (v-u)*(v-u)=(y-x)*(y-x) := by grind
  by_cases g : v-u<y-x
  · have f := OrderedRing.mul_lt_mul_of_pos_right g (show 0 < y-x by grind)
    have j := OrderedRing.mul_le_mul_of_nonneg_left (show v-u ≤ y-x by grind) (show 0 ≤ v-u by grind)
    grind
  · by_cases w : y-x<v-u
    · have f := OrderedRing.mul_lt_mul_of_pos_right w (show 0 < v-u by grind)
      have j := OrderedRing.mul_le_mul_of_nonneg_left (show y-x ≤ v-u by grind) (show 0 ≤ y-x by grind)
      grind
    · grind
#print axioms excess
#print axioms areaTwo
#print axioms threeSlots
#print axioms roundTrip
#print axioms gap
#print axioms linearCut
end Bounds
