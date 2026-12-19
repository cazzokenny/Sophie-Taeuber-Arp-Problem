import Plus.RootFixed
open Std Lean.Grind Orientation.Four Frames39 Frames39.Minty Frames39.Slice
namespace Octant
open Poly.Spectrum (MatrixData normD tadd)
set_option maxHeartbeats 1750000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {M : MatrixData I K} {s q y : I → K} {T : (I → K) → (I → K)}

theorem boundedResidual (b : mapOK M s q T) (x : I → K)
    (h : 0≤delta M.ids T x x) (i : I) :
    (diff (T x) x i)^2≤total M.ids q := by
  have n : radius M.ids (T x)=total M.ids q+total M.ids (fun j => normD (M.A x j)) := by
    unfold radius
    rw [show (fun i => (T x i)^2)=(fun i => q i+normD (M.A x i)) by funext j;exact (b x).2 j,totalPlus]
  have k := energy M x
  have l : radius M.ids (diff (T x) x)=radius M.ids (T x)-radius M.ids x-2*delta M.ids T x x := by
    unfold radius delta pairing;rw [←sumScale,←sumDiff,←sumDiff]
    apply congrArg (total M.ids);funext j;unfold diff;grind
  have z := OrderedRing.sq_nonneg (a:=M.b x)
  have r : (diff (T x) x i)^2≤radius M.ids (diff (T x) x) :=
    (each M.ids _ (fun _ => OrderedRing.sq_nonneg)).2 i (M.full i)
  grind

theorem largeTest {a d v Q : K} (p : 0<a) (pos : 0≤Q)
    (h : ∀ c,0<c → ∃ u,u^2≤Q ∧ c^2*d=a-u^2-2*c*v*u) : d≤0 := by
  by_cases z : d≤0
  · exact z
  let c := 1+(a+v^2+Q)*d⁻¹
  have r : c*d=d+(a+v^2+Q) := by
    unfold c;rw [show (1+(a+v^2+Q)*d⁻¹)*d=d+(a+v^2+Q)*(d⁻¹*d) by grind,
      Field.inv_mul_cancel (by grind)];grind
  have f := OrderedRing.sq_nonneg (a:=v)
  have dc : 0<d := by grind
  have u : 1<c := by
    by_cases b : 1<c
    · exact b
    have := OrderedRing.mul_le_mul_of_nonneg_right (show c≤1 by grind) (show 0≤d by grind);grind
  obtain ⟨w,h1,eq⟩ := h c (by grind)
  have g := OrderedRing.sq_nonneg (a:=w)
  have t := OrderedRing.sq_nonneg (a:=v+w)
  have s := OrderedRing.mul_le_mul_of_nonneg_left (show -2*v*w≤v^2+Q by grind) (show 0≤c by grind)
  have a1 := OrderedRing.mul_lt_mul_of_pos_right u p
  have a2 := OrderedRing.mul_lt_mul_of_pos_left (show a+v^2+Q<c*d by grind) (show 0<c by grind)
  grind

theorem escape (p : ∀ i,0<q i) (b : mapOK M s q T) (r : cone s y)
    (h : ∀ z,cone s z → 0≤delta M.ids T z y) :
    ∀ i,M.area y i=0 := by
  have neg (i : I) : M.area y i≤0 := by
    have pos : 0≤total M.ids q := (each M.ids q (by intro i;have := p i;grind)).1
    apply largeTest (v:=y i) (p i) pos
    intro c hc
    let z := scale c y
    have nz : cone s z := by
      intro j;have := OrderedRing.mul_le_mul_of_nonneg_left (r j) (show 0≤c by grind)
      unfold z scale;grind
    have k : 0≤delta M.ids T z z := by
      unfold z delta
      rw [scaleLinear (pairLinear _ _)]
      have := OrderedRing.mul_le_mul_of_nonneg_left (h z nz) (show 0≤c by grind)
      unfold z delta at this;grind
    refine ⟨_,boundedResidual b z k i,?_⟩
    have l : normD (M.A z i)=c^2*normD (M.A y i) := by
      rw [show z=LinearProof.plus (fun _ => 0) c y by funext;dsimp only [z,scale,LinearProof.plus];grind,
        M.linear,M.zeroA];dsimp only [normD,tadd];grind
    have a := (b z).2 i
    rw [l] at a
    change c^2*(y i^2-normD (M.A y i))=q i-(T z i-c*y i)^2-2*c*y i*(T z i-c*y i)
    grind
  have e := equality M.ids (M.area y) (fun i _ => neg i)
  have k : total M.ids (M.area y)=(M.b y)^2 := by
    unfold MatrixData.area;rw [sumDiff]
    have := energy M y;unfold radius at this;grind
  have u := e.1
  have := OrderedRing.sq_nonneg (a:=M.b y)
  exact fun i => e.2 (by grind) i (M.full i)
#print axioms escape
end Octant
