import Plus.Elimination
import Poly.Reality
/-!
Study 08, Theorem "Real and simple solutions". The matrix hypotheses
are linearity and the norm identity in the paper. The real field may be
any linearly ordered field. Complex equations are the two polynomial
equations on real and imaginary parts. No completeness is needed.
-/
open Std Lean.Grind LinearProof
namespace Poly.Spectrum
variable {K I : Type} [Field K]
def tadd (x : Triple K) (a : K) (y : Triple K) : Triple K :=
  (x.1+a*y.1,x.2.1+a*y.2.1,x.2.2+a*y.2.2)
structure MatrixData (I K : Type) [Field K] where
  ids : List I
  nodup : ids.Nodup
  full : ∀ i, i ∈ ids
  A : (I → K) → I → Triple K
  b : (I → K) → K
  linear : ∀ x y c i, A (plus x c y) i = tadd (A x i) c (A y i)
  row : ∀ x y c, b (plus x c y) = b x + c*b y
  isometry : ∀ x, total (fun i => normD (A x i)) ids + (b x)^2 =
    total (fun i => (x i)^2) ids

namespace MatrixData
variable (M : MatrixData I K)
def area (x : I → K) (i : I) := (x i)^2 - normD (M.A x i)
def root (q x : I → K) := ∀ i, M.area x i = q i
def complexRoot (q x v : I → K) :=
    (∀ i, M.area x i - M.area v i = q i) ∧
    (∀ i, x i * v i = dotD (M.A x i) (M.A v i))
def J (x v : I → K) (i : I) :=
  2*(x i * v i - dotD (M.A x i) (M.A v i))

theorem expansion (x v : I → K) (c : K) (i : I) :
    M.area (plus x c v) i = M.area x i + c*M.J x v i + c^2*M.area v i := by
  unfold area J;rw [M.linear];dsimp only [plus,tadd,normD,dotD];grind

theorem linearJ (x : I → K) : lin (M.J x) := by
  intro y z c i
  unfold J;rw [M.linear];dsimp only [plus,dotD,tadd];grind

theorem zeroA (i : I) : M.A (fun _ => 0) i = (0,0,0) := by
  let z := fun _ : I => (0 : K)
  have a := M.linear z z 1 i
  have e : plus z 1 z = z := by funext;dsimp [z,plus];grind
  rw [e] at a
  change M.A z i = (0,0,0)
  generalize M.A z i = p at *
  rcases p with ⟨a1,a2,a3⟩
  simp only [tadd,Prod.mk.injEq] at *
  grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem energy (x : I → K) :
    total (fun i => normD (M.A x i)) M.ids ≤ total (fun i => (x i)^2) M.ids := by
  have s := M.isometry x
  have h := OrderedRing.sq_nonneg (a:=M.b x)
  grind

theorem real (q x v : I → K) (hq : ∀ i, 0 < q i) (h : M.complexRoot q x v) :
    v = (fun _ => 0) ∧ M.root q x := by
  have g := total_reality M.ids x v q (M.A x) (M.A v) (M.energy v)
    (fun i _ => hq i) (fun i _ => by have l := h.1 i; unfold area at l; grind)
    (fun i _ => h.2 i)
  have hv : v = (fun _ => 0) := funext fun i => g i (M.full i)
  refine ⟨hv,?_⟩
  intro i
  have k := h.1 i
  rw [hv] at k
  unfold area at *
  rw [M.zeroA] at k
  dsimp only [normD] at *
  grind

theorem regular (x : I → K) (h : ∀ i, 0 < M.area x i) (v : I → K)
    (z : ∀ i, M.J x v i=0) : ∀ i, v i=0 := by
  have p := kernel_zero M.ids x v (fun i => normD (M.A x i)) (fun i => normD (M.A v i))
    (fun _ _ => posD _) (fun _ _ => posD _) (M.energy v)
  have cs (i) : (x i*v i)^2 ≤ normD (M.A x i)*normD (M.A v i) := by
    have e := z i
    unfold J at e
    rw [show x i*v i = dotD (M.A x i) (M.A v i) by grind]
    exact csD _ _
  exact fun i => p (fun k _ => cs k) (fun k _ _ => by have b := h k; unfold area at b; grind) i (M.full i)

theorem invertible (x : I → K) (h : ∀ i, 0 < M.area x i) (y : I → K) :
    ∃ v, M.J x v=y ∧ ∀ w, M.J x w=y → w=v :=
  solvable M.ids M.nodup M.full (M.J x) (M.linearJ x) (M.regular x h) y

theorem crossStrict (x y : K) (a b : Triple K)
    (px : 0 < x^2 - normD a) (py : 0 < y^2 - normD b) (p : 0 < x*y) :
    dotD a b < x*y := by
  have h := csD a b
  have h1 := posD a
  have h2 := posD b
  have l : normD a < x^2 := by grind
  have r : normD b < y^2 := by grind
  have m := OrderedRing.mul_le_mul_of_nonneg_right (show normD a ≤ x^2 by grind) h2
  have n := OrderedRing.mul_lt_mul_of_pos_left r (show 0 < x^2 by grind)
  by_cases g : dotD a b < x*y
  · exact g
  · have t := OrderedRing.mul_le_mul_of_nonneg_left (show x*y ≤ dotD a b by grind)
      (show 0 ≤ dotD a b by grind)
    have u := OrderedRing.mul_le_mul_of_nonneg_right (show x*y ≤ dotD a b by grind)
      (show 0 ≤ x*y by grind)
    grind

theorem orthant (q x y : I → K) (hq : ∀ i, 0 < q i)
    (hx : M.root q x) (hy : M.root q y) (sign : ∀ i, 0 < x i*y i) :
    x=y := by
  have pos (i) : 0 < M.area (plus x 1 y) i := by
    have rx := hx i
    have ry := hy i
    have a := hq i
    have c := crossStrict (x i) (y i) (M.A x i) (M.A y i)
      (show 0 < M.area x i by rw [rx];exact a) (show 0 < M.area y i by rw [ry];exact a) (sign i)
    rw [M.expansion,rx,ry]
    unfold J;grind
  have z (i) : M.J (plus x 1 y) (plus x (-1) y) i=0 := by
    have a := hx i;have b := hy i
    unfold J;rw [M.linear,M.linear]
    simp only [plus,area,normD,dotD,tadd] at *
    grind
  funext i
  have h := M.regular _ pos _ z i
  dsimp only [plus] at h;grind

/-- Complex Jacobian at a real root acts on the two components separately. -/
def complexJ (x v r s : I → K) := (fun i => M.J x r i - M.J v s i,
    fun i => M.J x s i + M.J v r i)

theorem simple (q x v : I → K) (hq : ∀ i, 0 < q i) (h : M.complexRoot q x v) :
    v = (fun _ => 0) ∧ (∀ i, x i ≠ 0) ∧
    (∀ a b, ∃ r s, M.complexJ x v r s = (a,b) ∧
      ∀ r' s', M.complexJ x v r' s' = (a,b) → r'=r ∧ s'=s) ∧
    (∀ y w, M.complexRoot q y w → (∀ i, 0 < x i*y i) → x=y ∧ v=w) := by
  obtain ⟨hv,hx⟩ := M.real q x v hq h
  have pos (i) : 0 < M.area x i := by rw [hx i]; exact hq i
  refine ⟨hv,?_,?_,?_⟩
  · intro i z
    have a := pos i;have b := posD (M.A x i)
    unfold area at a;rw [z] at a;grind
  · intro a b
    have e (r s) : M.complexJ x v r s = (M.J x r,M.J x s) := by
      rw [hv]; unfold complexJ
      apply Prod.ext <;> funext i <;> dsimp only <;> unfold J <;> rw [M.zeroA] <;>
        dsimp only [dotD] <;> grind
    obtain ⟨r,hr,ur⟩ := M.invertible x pos a
    obtain ⟨s,hs,us⟩ := M.invertible x pos b
    refine ⟨r,s,by rw [e,hr,hs],?_⟩
    intro r' s' hh
    rw [e,Prod.mk.injEq] at hh
    exact ⟨ur r' hh.1,us s' hh.2⟩
  · intro y w hy sign
    obtain ⟨hw,ry⟩ := M.real q y w hq hy
    exact ⟨M.orthant q x y hq hx ry sign,hv.trans hw.symm⟩
#print axioms simple
#print axioms expansion
end MatrixData
end Poly.Spectrum
