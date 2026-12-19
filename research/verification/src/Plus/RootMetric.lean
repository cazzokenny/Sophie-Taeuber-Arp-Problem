import Plus.RootMap
open Std Lean.Grind Orientation.Four Frames39 Frames39.Slice
namespace Octant
open Poly.Spectrum (MatrixData Triple normD dotD csD posD tadd)
set_option maxHeartbeats 1550000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {M : MatrixData I K} {s q : (I → K)}

def radius (L : List I) (x : I → K) := total L (fun i => (x i)^2)
omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem compat (L : List I) (f : I → K) :
    total L f=Poly.Spectrum.total f L := by
  induction L with
  | nil => rfl
  | cons a l ih => simp only [total,List.map_cons,List.sum_cons,Poly.Spectrum.total] at ih ⊢;rw [ih]
omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem energy (M : MatrixData I K) (x : I → K) :
    total M.ids (fun i => normD (M.A x i))+(M.b x)^2=radius M.ids x := by
  unfold radius;rw [compat,compat];exact M.isometry x
theorem leSum (L : List I) (f g : I → K) (h : ∀ i, f i≤g i) :
    total L f≤total L g := by
  rw [compat,compat];exact Poly.Spectrum.compare f g L (fun i _ => h i)
def mapOK (M : MatrixData I K) (s q : I → K) (T : (I → K) → (I → K)) :=
  ∀ x,strict s (T x) ∧ ∀ i,(T x i)^2=q i+normD (M.A x i)
theorem build (lub : completeOrder K) (M : MatrixData I K)
    (p : ∀ i,0<q i) (hs : signs s) :
    ∃ T,mapOK M s q T := by
  have z (x : I → K) (i : I) : ∃ t,0<t ∧ t^2=q i+normD (M.A x i) :=
    positiveRoot lub (by have := p i;have := posD (M.A x i);grind)
  let v := fun x i => Classical.choose (z x i)
  refine ⟨fun x i => s i*v x i,?_⟩
  intro x
  constructor <;> intro i <;>
    have h : 0<v x i ∧ (v x i)^2=q i+normD (M.A x i) := Classical.choose_spec (z x i)
  all_goals dsimp only;rcases hs i with e|e <;> rw [e] <;> grind

theorem distance {x y a : K} {r t : Triple K} (p : 0<a) (u : 0<x*y)
    (lx : x^2=a+normD r) (ly : y^2=a+normD t) :
    (x-y)^2≤normD (tadd r (-1) t) := by
  have g : 2*dotD r t≤normD r+normD t := by
    have := posD (tadd r (-1) t)
    dsimp only [dotD,normD,tadd] at *;grind
  have a1 := csD r t
  have a2 := OrderedRing.mul_le_mul_of_nonneg_left g (show 0≤a by grind)
  have h : (a+dotD r t)^2≤(x*y)^2 := by
    rw [show (x*y)^2=x^2*y^2 by grind,lx,ly];grind
  have m : a+dotD r t≤x*y := by
    by_cases z : a+dotD r t≤x*y
    · exact z
    have o := OrderedRing.mul_lt_mul_of_pos_right (show x*y<a+dotD r t by grind) u
    have := OrderedRing.mul_lt_mul_of_pos_left (show x*y<a+dotD r t by grind) (show 0<a+dotD r t by grind)
    grind
  dsimp only [normD,dotD,tadd] at m lx ly ⊢;grind

variable {T : (I → K) → (I → K)}
theorem nonexp (p : ∀ i,0<q i) (hs : signs s) (b : mapOK M s q T) (x y : I → K) :
    radius M.ids (diff (T x) (T y))≤radius M.ids (diff x y) := by
  have d (i : I) : (diff (T x) (T y) i)^2≤normD (M.A (diff x y) i) := by
    rw [show diff x y=LinearProof.plus x (-1) y by funext j;unfold diff LinearProof.plus;grind,M.linear]
    exact distance (p i) (aligned hs (b x).1 (b y).1 i) ((b x).2 i) ((b y).2 i)
  have a := leSum M.ids _ _ d
  have := energy M (diff x y)
  have := OrderedRing.sq_nonneg (a:=M.b (diff x y))
  unfold radius at *;grind
#print axioms nonexp
end Octant
