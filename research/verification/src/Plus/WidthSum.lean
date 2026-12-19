import Plus.WidthLorentz
import Plus.WidthFlux
open Std Lean.Grind
namespace Drift
set_option maxHeartbeats 1700000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {A x y z D E F h : K}

theorem relax (l : 0<A) (d : 0≤D)
    (e : (4*A+D)*h^2≤D*(2*(4*A+D)+(2*x)^2)) :
    A*h^2≤D*(2*A+x^2) := by
  have q := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=D)) (OrderedRing.sq_nonneg (a:=x))
  have u := OrderedRing.mul_le_mul_of_nonneg_left e (show 0≤A by grind)
  by_cases j : A*h^2≤D*(2*A+x^2)
  · exact j
  have := OrderedRing.mul_lt_mul_of_pos_left (show D*(2*A+x^2)<A*h^2 by grind) (show 0<4*A+D by grind)
  grind

theorem sqMon (l : 0≤x) (u : x≤y) : x^2≤y^2 := by
  have := OrderedRing.mul_nonneg (show 0≤y-x by grind) (show 0≤y+x by grind);grind

theorem denominators (l : 0<A) (p : 0≤x) (q : 0≤y) (r : 0≤z)
    (a : x*y≤A) (b : y*z≤A) (c : z*x≤A) :
    (2*A+x^2)*(2*A+y^2)*(2*A+z^2)≤A*((2*A+x^2)*(2*A+y^2)+
      (2*A+y^2)*(2*A+z^2)+(2*A+z^2)*(2*A+x^2)) := by
  have u := OrderedRing.mul_nonneg p q
  have v := OrderedRing.mul_nonneg q r
  have w := OrderedRing.mul_nonneg r p
  have m : 0≤A := by grind
  have i := OrderedRing.mul_le_mul_of_nonneg_left (sqMon u a) m
  have j := OrderedRing.mul_le_mul_of_nonneg_left (sqMon v b) m
  have k := OrderedRing.mul_le_mul_of_nonneg_left (sqMon w c) m
  have s := OrderedRing.mul_le_mul_of_nonneg_right a (OrderedRing.mul_nonneg v w)
  have t := OrderedRing.mul_le_mul_of_nonneg_right b (OrderedRing.mul_nonneg m w)
  have f := OrderedRing.mul_le_mul_of_nonneg_right c (OrderedRing.mul_nonneg m m)
  grind

theorem combine (p : 0<x) (q : 0<y) (r : 0<z) (j : 0≤h)
    (e : x*y*z≤A*(x*y+y*z+z*x)) (a : A*h≤D*x) (b : A*h≤E*y) (c : A*h≤F*z) :
    h ≤ D+E+F := by
  have g := OrderedRing.mul_pos p q
  have i := OrderedRing.mul_pos q r
  have k := OrderedRing.mul_pos r p
  have u := OrderedRing.mul_le_mul_of_nonneg_right a (show 0≤y*z by grind)
  have v := OrderedRing.mul_le_mul_of_nonneg_right b (show 0≤z*x by grind)
  have w := OrderedRing.mul_le_mul_of_nonneg_right c (show 0≤x*y by grind)
  have f := OrderedRing.mul_le_mul_of_nonneg_left e j
  by_cases s : h≤D+E+F
  · exact s
  have := OrderedRing.mul_lt_mul_of_pos_right (show D+E+F<h by grind) (OrderedRing.mul_pos g r)
  grind

theorem triple (l : 0<A) (p : 0≤x) (q : 0≤y) (r : 0≤z)
    (a : x*y≤A) (b : y*z≤A) (c : z*x≤A)
    (k : A*h^2≤D*(2*A+x^2)) (j : A*h^2≤E*(2*A+y^2)) (m : A*h^2≤F*(2*A+z^2)) :
    h^2≤D+E+F := by
  have := OrderedRing.sq_nonneg (a:=x)
  have := OrderedRing.sq_nonneg (a:=y)
  have := OrderedRing.sq_nonneg (a:=z)
  exact combine (by grind) (by grind) (by grind) OrderedRing.sq_nonneg
    (denominators l p q r a b c) k j m
#print axioms triple
end Drift
