import Plus.StableNecessity
open Std Lean.Grind LinearProof Frames39 Frames39.Grouping
open Poly.Spectrum (Triple tadd normD dotD MatrixData posD csD)
namespace Stable25
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

open Frames39.Slice
variable {M : MatrixData I K} {G : Moves K} {r : I → I} {T : List I}

structure Gauge (M : MatrixData I K) (G : Moves K) (r : I → I) (u : I → Turn K) : Prop where
  equiv : ∀ i j, final M G i j ↔ r i=r j
  good : ∀ i,G.ok (u i)
  common : ∀ i x,flat (final M G) x → M.A x (r i)=u i (M.A x i)

theorem gauge (M : MatrixData I K) (G : Moves K) : ∃ r u, Gauge M G r u := by
  have h := finalEquiv M G
  have w (i : I) : ∃ j,final M G i j := ⟨i,h.refl i⟩
  let r (i : I) := Classical.choose (w i)
  have g (i : I) : final M G i (r i) := Classical.choose_spec (w i)
  have co (i j : I) : final M G i j ↔ r i=r j := by
    constructor
    · intro a
      have same (f t : I → Prop) (p : ∃ k,f k) (q : ∃ k,t k) (e : f=t) :
          Classical.choose p=Classical.choose q := by subst t;rfl
      exact same _ _ (w i) (w j) (by funext k;exact propext ⟨fun b => h.trans (h.symm a) b,fun b => h.trans a b⟩)
    intro a
    have p := g i;rw [a] at p
    exact h.trans p (h.symm (g j))
  have f (i : I) : ∃ v,G.ok v ∧ agreesOn M (final M G) (r i) i v := by
    have e : split M G (final M G) (r i) i := by rw [←fixed];exact h.symm (g i)
    exact e.2
  exact ⟨r,fun i => Classical.choose (f i),co,fun i => (Classical.choose_spec (f i)).1,
    fun i => (Classical.choose_spec (f i)).2⟩

def dist (y : I → K) (v : I → Triple K) (i j : I) :=
  delta (y i) (y j) (v i) (v j)

def sums (T : List I) (v : I → Triple K) : Triple K :=
  (total T (fun i => (v i).1),total T (fun i => (v i).2.1),total T (fun i => (v i).2.2))

theorem scalar (T : List I) (x : I → K) :
    total T (fun i => total T (fun j => (x i-x j)^2)) =
    2*(size T*total T (fun i => (x i)^2)-(total T x)^2) := by
  simpa only [gap,pairing,Semiring.pow_two] using pairs T x x

theorem expandD (x y : Triple K) :
    normD (minus x y)=(x.1-y.1)^2+3*(x.2.1-y.2.1)^2+3*(x.2.2-y.2.2)^2 := by
  simp only [minus,tadd,normD];grind

theorem vectorSum (T : List I) (v : I → Triple K) :
    total T (fun i => total T (fun j => normD (minus (v i) (v j)))) =
      2*(size T*total T (fun i => normD (v i))-normD (sums T v)) := by
  simp only [expandD,totalPlus,sumScale]
  rw [scalar T (fun i => (v i).1),scalar T (fun i => (v i).2.1),scalar T (fun i => (v i).2.2)]
  simp only [normD,totalPlus,sumScale,sums];grind

theorem pairIdentity (T : List I) (x : I → K) (v : I → Triple K) (b : total T x=0) :
    total T (fun i => total T (dist x v i)) =
      2*(size T*total T (fun i => (x i)^2-normD (v i))+normD (sums T v)) := by
  unfold dist delta
  simp only [sumDiff]
  rw [scalar,vectorSum,b];grind

variable {u : I → Turn K}
def oriented (M : MatrixData I K) (u : I → Turn K) (x : I → K) :=
  fun i => u i (M.A x i)

theorem invariant (h : Gauge M G r u) (x y : I → K) (w : flat (final M G) y)
    {i j : I} (e : r i=r j) :
    dist x (oriented M u x) i j =
    dist (plus x (-1) y) (oriented M u (plus x (-1) y)) i j := by
  have a := w i j ((h.equiv i j).mpr e)
  have t := h.common i y w;rw [e,h.common j y w] at t
  unfold dist oriented
  rw [M.linear,M.linear,G.linear (h.good i),G.linear (h.good j)]
  simp only [delta,minus,normD,plus,tadd,a,t];grind

theorem totalArea (M : MatrixData I K) (x : I → K) :
    0≤total M.ids (M.area x) := by
  have same (f : I → K) (l : List I) : total l f=Poly.Spectrum.total f l := by
    induction l with
    | nil => simp [total,Poly.Spectrum.total]
    | cons i l ih => simp only [total,Poly.Spectrum.total,List.map_cons,List.sum_cons] at *;rw [ih]
  unfold MatrixData.area
  rw [sumDiff,same,same]
  have := M.energy x;grind
end Stable25
