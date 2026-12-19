import Plus.RootEither
open Std Lean.Grind Orientation.Four Frames39 Frames39.Minty Frames39.Slice
namespace Octant
open Poly.Spectrum (MatrixData)
set_option maxHeartbeats 1900000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {M : MatrixData I K} {s q x : I → K} {T : (I → K) → (I → K)}
def delta (L : List I) (T : (I → K) → (I → K)) (x : I → K) := pairing L (diff (T x) x)
theorem negative (p : ∀ i,0<q i) (hs : signs s) (b : mapOK M s q T) :
    decreasing (cone s) (delta M.ids T) := by
  intro x y _ _
  let v := diff y x
  have k := nonexp p hs b y x
  unfold radius at k
  have r := leSum M.ids
    (fun i => 2*(diff (T y) y i*v i-diff (T x) x i*v i))
    (fun i => (diff (T y) (T x) i)^2-(v i)^2)
    (by intro i;have := OrderedRing.sq_nonneg (a:=diff (T y) (T x) i-v i)
        dsimp only [diff,v] at *;grind)
  rw [sumScale,sumDiff,sumDiff] at r
  unfold v at r;unfold delta pairing;grind

theorem finiteRoot (p : ∀ i,0<q i) (hs : signs s) (b : mapOK M s q T)
    (u : cone s x) (h : ∀ z,cone s z → delta M.ids T z (diff z x)≤0) : T x=x := by
  let c := (4:K)⁻¹
  have v : c*4=1 := Field.inv_mul_cancel (by grind)
  have a : 0≤c ∧ c≤1 := by grind
  let z := segment x (T x) c
  let d := diff z x
  let r := diff (T z) (T x)
  have ez (i : I) : T x i=x i+4*d i := by
    have q := congrArg (fun t : K => t*(T x i-x i)) v
    dsimp only [d,z,segment,diff,move] at *;grind
  have eq (i : I) : diff (T z) z i=r i+3*d i := by
    have j := ez i;unfold r d diff at *;grind
  have hz : cone s z := convexCone _ _ _ _ u (by intro i;have := (b x).1 i;grind) a.1 a.2
  have k := h z hz
  have h1 := nonexp p hs b z x
  have j := leSum M.ids
    (fun i => 5*(d i)^2-(r i)^2) (fun i => 2*(diff (T z) z i*d i))
    (by intro i;have := OrderedRing.sq_nonneg (a:=r i+d i);dsimp only;rw [eq];grind)
  rw [sumDiff,sumScale,sumScale] at j
  change radius M.ids r≤radius M.ids d at h1
  change pairing M.ids (diff (T z) z) d≤0 at k
  change 5*radius M.ids d-radius M.ids r≤2*pairing M.ids (diff (T z) z) d at j
  have t := each M.ids (fun i => (d i)^2) (fun i => OrderedRing.sq_nonneg)
  funext i
  have e : d i^2≤radius M.ids d := t.2 _ (M.full i)
  by_cases m : d i=0
  · have := ez i;rw [m] at this;grind
  have := OrderedRing.sq_pos m;grind
#print axioms finiteRoot
end Octant
