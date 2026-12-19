import Plus.CubicReal
open Std Lean.Grind Orientation.Four Frames39 Frames39.Minty Frames39.Slice
namespace Three.Real
set_option maxHeartbeats 3000000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {R x y r : K}

theorem gap (h : R<1) (a : 0<r) (b : 2*r<1)
    (e : 3*R*r^2*(1-r)=2*(1-2*r)) :
    3*R*r*(1-r)<2-3*r ∧ 3*R*(1-r)^2<1 := by
  have i := OrderedRing.mul_lt_mul_of_pos_left (show 0<1-r by grind) a
  have j := OrderedRing.mul_lt_mul_of_pos_left i a
  have w := OrderedRing.mul_lt_mul_of_pos_right h (show 0<r^2*(1-r) by grind)
  have v : 0<1-3*(1-r)^2 := by
    by_cases q : 0<1-3*(1-r)^2
    · exact q
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 1-3*(1-r)^2≤0 by grind)
      (show 0≤r+1 by grind)
    grind
  constructor
  · by_cases q : 3*R*r*(1-r)<2-3*r
    · exact q
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 2-3*r≤3*R*r*(1-r) by grind) (show 0≤r by grind)
    grind
  have z := OrderedRing.mul_lt_mul_of_pos_left (show 0<1-r by grind) (show 0<1-r by grind)
  have := OrderedRing.mul_lt_mul_of_pos_right h (show 0<(1-r)^2 by grind)
  grind

def Point (R x y : K) := 0<x ∧ x<R ∧ 0<y ∧ x+y<1 ∧
  3*(R-x)*y=R ∧ 3*x*(2*y+x)=2*R

theorem makePoint (p : 0<R) (h : R<1) (a : 0<r) (b : 2*r<1)
    (e : 3*R*r^2*(1-r)=2*(1-2*r)) (v : 3*(1-r)*y=1) :
    Point R (R*r) y ∧ R-R*r<y := by
  obtain ⟨s,t⟩ := gap h a b e
  have w : 0<1-r := by grind
  have i := OrderedRing.mul_lt_mul_of_pos_left a p
  have j := OrderedRing.mul_lt_mul_of_pos_left (show r<1 by grind) p
  have u : 0<y := by
    by_cases q : 0<y
    · exact q
    have := OrderedRing.mul_le_mul_of_nonneg_left (show y≤0 by grind) (show 0≤1-r by grind)
    grind
  have l : R*r+y<1 := by
    by_cases q : R*r+y<1
    · exact q
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 1≤R*r+y by grind) (show 0≤1-r by grind)
    grind
  have q : R-R*r<y := by
    by_cases k : R-R*r<y
    · exact k
    have := OrderedRing.mul_le_mul_of_nonneg_left (show y≤R-R*r by grind) (show 0≤1-r by grind)
    grind
  refine ⟨⟨by grind,by grind,u,l,?_,?_⟩,q⟩
  · have g := congrArg (fun z => R*z) v;dsimp only at g;grind
  have g := congrArg (fun z => R*z) e
  have k := congrArg (fun z => 2*R*r*z) v
  dsimp only at g k
  have z : (3*(R*r)*(2*y+R*r)-2*R)*(1-r)=0 := by grind
  grind
#print axioms makePoint
end Three.Real
