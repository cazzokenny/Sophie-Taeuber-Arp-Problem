import Plus.CubicExit
open Std Lean.Grind Orientation.Four Frames39 Frames39.Minty Frames39.Slice
namespace Three.Real
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {R x y u v : K}

theorem compare (a : Point R x y) (b : Point R u v) : x≤u := by
  obtain ⟨i,j,k,_,l,m⟩ := a
  obtain ⟨s,t,w,_,d,e⟩ := b
  by_cases g : x≤u
  · exact g
  have h : v<y := by
    by_cases q : v<y
    · exact q
    have := OrderedRing.mul_le_mul_of_nonneg_left (show y≤v by grind) (show 0≤R-x by grind)
    have := OrderedRing.mul_lt_mul_of_pos_right (show R-x<R-u by grind) w
    grind
  have := OrderedRing.mul_lt_mul_of_pos_left (show 2*v+u<2*y+x by grind) s
  have := OrderedRing.mul_lt_mul_of_pos_right (show u<x by grind) (show 0<2*y+x by grind)
  grind

theorem unique (a : Point R x y) (b : Point R u v) : x=u ∧ y=v := by
  have e := compare a b
  have f := compare b a
  have m : x=u := by grind
  subst u
  obtain ⟨_,j,_,_,l,_⟩ := a
  obtain ⟨_,_,_,_,d,_⟩ := b
  have q : (R-x)*(y-v)=0 := by grind
  have w : 0<R-x := by grind
  constructor
  · rfl
  by_cases z : y<v
  · have := OrderedRing.mul_lt_mul_of_pos_left z w;grind
  by_cases z : v<y
  · have := OrderedRing.mul_lt_mul_of_pos_left z w;grind
  grind

/-- Unit long side, short side R. The three target areas are R/3. -/
theorem junction (lub : completeOrder K) (p : 0<R) (h : R<1) :
    ∃ x y, Point R x y ∧ R-x<y ∧ ∀ u v, Point R u v → x=u ∧ y=v := by
  obtain ⟨t,l,g,b,_⟩ := root lub p
  let r := t*(2:K)⁻¹
  have q : 2*r=t := by
    unfold r
    rw [show 2*(t*(2:K)⁻¹)=2*(2:K)⁻¹*t by grind,Field.mul_inv_cancel (by grind)]
    grind
  unfold F at b
  rw [←q] at b
  have e : 3*R*r^2*(1-r)=2*(1-2*r) := by grind
  obtain ⟨i,j⟩ := makePoint p h (by grind) (by grind) e
    (y:=(3*(1-r))⁻¹) (Field.mul_inv_cancel (by grind))
  exact ⟨_,_,i,j,fun _ _ f => unique i f⟩
#print axioms junction
end Three.Real
