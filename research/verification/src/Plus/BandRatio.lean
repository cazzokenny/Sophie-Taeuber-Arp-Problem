import Std
open Std Lean.Grind
namespace Band
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem rowGap (r z t g e : K) (a : 0<r) (b : r<1) (d : 0<t) (c : t<1)
    (l : 0<e) (h : 1+2*e≤2*g) (u : g≤1)
    (R : r+g*r^2=z-g*z^2) (T : t*(1+z)=z) :
    e*r*t≤3*(t-r) := by
  have q : 0<g := by grind
  have k := OrderedRing.mul_pos q (OrderedRing.sq_pos (show r≠0 by grind))
  have v := OrderedRing.mul_nonneg (show 0≤g by grind) (OrderedRing.sq_nonneg (a:=z))
  have p : 0<z := by grind
  have w := OrderedRing.mul_pos d p
  have j := OrderedRing.mul_le_mul_of_nonneg_left h (OrderedRing.sq_nonneg (a:=z))
  have i := OrderedRing.mul_le_mul_of_nonneg_left h (OrderedRing.sq_nonneg (a:=t))
  have s := OrderedRing.sq_nonneg (a:=z-t)
  have B0 := OrderedRing.mul_pos l (OrderedRing.sq_pos (show z≠0 by grind))
  have B := OrderedRing.mul_pos l (OrderedRing.sq_pos (show t≠0 by grind))
  have m : r<t := by
    by_cases n : t≤r
    · have x := OrderedRing.mul_nonneg (show 0≤r-t by grind)
        (show 0≤g*(r+t) from OrderedRing.mul_nonneg (by grind) (by grind))
      grind
    grind
  have F := OrderedRing.mul_pos (show 0<t-r by grind) (show 0<2-g*(t+r) by
    have := OrderedRing.mul_le_mul_of_nonneg_right u (show 0≤t+r by grind);grind)
  have G := OrderedRing.mul_pos (OrderedRing.mul_pos l d) (show 0<t-r by grind)
  grind

theorem reciprocal (r t a b e : K) (p : 0<r) (q : 0<t)
    (u : a*r=1) (v : b*t=1) (gap : e*r*t≤3*(t-r)) :
    e≤3*(a-b) := by
  by_cases y : 3*(a-b)<e
  · have d := OrderedRing.mul_lt_mul_of_pos_right y (OrderedRing.mul_pos p q)
    rw [show 3*(a-b)*(r*t)=3*((a*r)*t-(b*t)*r) by grind,u,v] at d;grind
  grind
#print axioms rowGap
#print axioms reciprocal
end Band
