import Plus.RootEscape
open Std Lean.Grind Orientation.Four Frames39 Frames39.Minty Frames39.Slice
open LinearProof (plus)
namespace Octant
open Poly.Spectrum (MatrixData normD tadd csD dotD posD)
set_option maxHeartbeats 1600000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {M : MatrixData I K} {s q x y : I → K}
theorem nonnegativeJ (p : ∀ i,0<q i) (hs : signs s) (r : strict s x) (a : M.root q x)
    (d : cone s y) (t : ∀ i,M.area y i=0) (i : I) :
    0≤M.J x y i ∧ (M.J x y i=0 → y i=0) := by
  have h := csD (M.A x i) (M.A y i)
  have k := a i;have l := t i
  unfold MatrixData.area at k l
  have g := OrderedRing.mul_le_mul_of_nonneg_left (d i) (show 0≤s i*x i by have := r i;grind)
  have b : 0≤x i*y i := by rcases hs i with u|u <;> rw [u] at g <;> grind
  unfold MatrixData.J
  by_cases z : y i=0
  · have v : normD (M.A y i)=0 := by rw [z] at l;grind
    rw [v] at h
    have w : dotD (M.A x i) (M.A y i)=0 := by
      by_cases u : dotD (M.A x i) (M.A y i)=0
      · exact u
      have := OrderedRing.sq_pos u;grind
    rw [w,z];grind
  have f := OrderedRing.mul_lt_mul_of_pos_right
    (show normD (M.A x i)<x i^2 by have := p i;grind) (OrderedRing.sq_pos z)
  rw [show normD (M.A y i)=y i^2 by grind] at h
  have o : dotD (M.A x i) (M.A y i)<x i*y i := by
    by_cases u : dotD (M.A x i) (M.A y i)<x i*y i
    · exact u
    have e := OrderedRing.mul_le_mul_of_nonneg_right
      (show x i*y i≤dotD (M.A x i) (M.A y i) by grind) b
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (show x i*y i≤dotD (M.A x i) (M.A y i) by grind) (show 0≤dotD (M.A x i) (M.A y i) by grind)
    grind
  grind

theorem totalArea (M : MatrixData I K) (x : I → K) : total M.ids (M.area x)=(M.b x)^2 := by
  unfold MatrixData.area;rw [sumDiff]
  have := energy M x;unfold radius at this;grind

theorem obstruction (p : ∀ i,0<q i) (hs : signs s) (r : strict s x) (a : M.root q x)
    (d : cone s y) (t : ∀ i,M.area y i=0) : ∀ i,y i=0 := by
  have b : M.b y=0 := by
    have f := totalArea M y
    rw [show M.area y=(fun _ => 0) by funext i;exact t i] at f
    have v := sumScale M.ids 0 (fun _ => (0:K))
    simp only [show (0:K)*0=0 by grind] at v
    by_cases w : M.b y=0
    · exact w
    have := OrderedRing.sq_pos w;grind
  have z (i : I) : M.J x y i=M.area (plus x 1 y) i-M.area x i := by
    rw [M.expansion,t];grind
  have k : total M.ids (M.J x y)=0 := by
    rw [show M.J x y=(fun i => M.area (plus x 1 y) i-M.area x i) by funext i;exact z i,
        sumDiff,totalArea,totalArea,M.row,b];grind
  intro i
  have e := (each M.ids (M.J x y) (fun j => (nonnegativeJ p hs r a d t j).1)).2 i (M.full i)
  have u := nonnegativeJ p hs r a d t i
  exact u.2 (by grind)
#print axioms obstruction
end Octant
