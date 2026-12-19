import Plus.RootNoEscape
open Std Lean.Grind Orientation.Four Frames39 Frames39.Minty Frames39.Slice
namespace Octant
open Poly.Spectrum (MatrixData)
set_option maxHeartbeats 1300000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {M : MatrixData I K} {s q r : I → K}

def occupied (M : MatrixData I K) (q s : I → K) := ∃ x,strict s x ∧ M.root q x
def clear (M : MatrixData I K) (s : I → K) :=
    ∀ y,cone s y → (∀ i,M.area y i=0) → ∀ i,y i=0

theorem criterion (lub : completeOrder K) (M : MatrixData I K) (hs : signs s)
    (p : ∀ i,0<q i) : occupied M q s ↔ clear M s := by
  constructor
  · rintro ⟨x,h,k⟩ y d t;exact obstruction p hs h k d t
  intro ok
  obtain ⟨T,b⟩ := build lub M p hs
  have l (x : I → K) : linear (delta M.ids T x) := pairLinear _ _
  rcases eitherWay lub M.ids M.full hs l (negative p hs b) with ⟨x,h,d⟩|⟨y,r,j,f⟩
  · have u := b x
    rw [finiteRoot p hs b h d] at u
    refine ⟨x,u.1,?_⟩
    intro i;unfold MatrixData.area;rw [u.2];grind
  have a := ok y r (escape p b r f)
  rw [show y=(fun _ => 0) by funext i;exact a i,(pairLinear _ _).zero] at j
  grind

theorem independent (lub : completeOrder K) (M : MatrixData I K) (hs : signs s)
    (p : ∀ i,0<q i) (u : ∀ i,0<r i) : occupied M q s ↔ occupied M r s :=
  (criterion lub M hs p).trans (criterion lub M hs u).symm
#print axioms criterion
#print axioms independent
end Octant
