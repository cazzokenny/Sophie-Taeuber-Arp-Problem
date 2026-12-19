import Plus.SkewBound
open Std Lean.Grind Orientation.Four
namespace Frames39.Minty
set_option maxHeartbeats 1450000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem negativeSlope {a b t : K} (h : a<0) :
    b+t*a≤0 ↔ -b*a⁻¹≤t := by
  have e : -b*a⁻¹*a= -b := by rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind)];grind
  constructor
  · intro u
    by_cases r : -b*a⁻¹≤t
    · exact r
    have := OrderedRing.mul_lt_mul_of_pos_right (show t< -b*a⁻¹ by grind) (show 0< -a by grind)
    grind
  intro r
  have := OrderedRing.mul_le_mul_of_nonneg_right r (show 0≤ -a by grind)
  grind

theorem positiveSlope {a b t : K} (h : 0<a) :
    b+t*a≤0 ↔ t≤ -b*a⁻¹ := by
  have e : -b*a⁻¹*a= -b := by rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind)];grind
  constructor
  · intro u
    by_cases r : t≤ -b*a⁻¹
    · exact r
    have := OrderedRing.mul_lt_mul_of_pos_right (show -b*a⁻¹<t by grind) h
    grind
  intro r
  have := OrderedRing.mul_le_mul_of_nonneg_right r (show 0≤a by grind)
  grind

/-- Infinite one-variable elimination by taking the supremum of all lower endpoints. -/
theorem line (lub : completeOrder K) (P : I → Prop) (a b : I → K)
    (lo : ∃ i,P i ∧ a i<0) (hi : ∃ i,P i ∧ 0<a i)
    (flat : ∀ i,P i → a i=0 → b i≤0)
    (cross : ∀ i j,P i → P j → a i<0 → 0<a j → a j*b i-a i*b j≤0) :
    ∃ t,∀ i,P i → b i+t*a i≤0 := by
  let L := fun t => ∃ i,P i ∧ a i<0 ∧ t= -b i*(a i)⁻¹
  have up (j : I) (pj : P j) (h : 0<a j) (t : K) (pt : L t) :
      t≤ -b j*(a j)⁻¹ := by
    obtain ⟨i,pi,g,rfl⟩ := pt
    apply (negativeSlope g).mp
    have r := cross _ _ pi pj g h
    have e : (-b j*(a j)⁻¹)*a j= -b j := by
      rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind)];grind
    by_cases z : b i+ -b j*(a j)⁻¹*a i≤0
    · exact z
    have s := OrderedRing.mul_lt_mul_of_pos_right (show 0<b i+ -b j*(a j)⁻¹*a i by grind) h
    rw [show (b i+ -b j*(a j)⁻¹*a i)*a j=b i*a j+(-b j*(a j)⁻¹*a j)*a i by grind,e] at s
    grind
  obtain ⟨i,pi,g⟩ := lo
  obtain ⟨j,pj,h⟩ := hi
  obtain ⟨t,u,m⟩ := lub L ⟨_,i,pi,g,rfl⟩ ⟨_,up j pj h⟩
  refine ⟨t,?_⟩
  intro w pw
  by_cases l : a w<0
  · exact (negativeSlope l).mpr (u _ ⟨w,pw,l,rfl⟩)
  by_cases s : 0<a w
  · exact (positiveSlope s).mpr (m _ (up w pw s))
  have := flat w pw (by grind)
  rw [show a w=0 by grind];grind
#print axioms line
end Frames39.Minty
