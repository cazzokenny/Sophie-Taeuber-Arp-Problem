import Plus.GroupVariance
open Std Lean.Grind
namespace Frames39.Grouping
open Minty Slice
set_option maxHeartbeats 1800000
variable {I K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

variable [DecidableEq I]

def block (L : List I) (r : I → I) (i : I) := L.filter (fun j => decide (r j=r i))
def rest (L : List I) (r : I → I) (i : I) := L.filter (fun j => decide (r j≠r i))
theorem join (L : List I) (f : I → K) (r : I → I) (i : I) :
    total L f=total (block L r i) f+total (rest L r i) f := by
  induction L with
  | nil => simp [total,block,rest];grind
  | cons j l ih =>
    by_cases h : r j=r i <;>
      simp only [total,block,rest,List.filter_cons,List.map_cons,List.sum_cons] at ih ⊢ <;> grind

theorem groupBound (L : List I) (r : I → I) (x y : I → K)
    (bal : ∀ i∈L,total (block L r i) x+total (block L r i) y=0)
    (neg : ∀ i∈L,∀ j∈L,r i=r j → gap x y i j≤0) :
    pairing L x y≤0 ∧ (pairing L x y=0 → ∀ i∈L,∀ j∈L,r i=r j → gap x y i j=0) := by
  cases shape : L with
  | nil => simp [pairing,total];grind
  | cons i T =>
    rw [shape] at bal neg
    let S := i::T
    let B := block S r i
    let R := rest S r i
    have bi : i∈B := by simp [B,S,block]
    have mb (j : I) : j∈B ↔ j∈S ∧ r j=r i := by simp [B,block]
    have mr (j : I) : j∈R ↔ j∈S ∧ r j≠r i := by simp [R,rest]
    have l : R.length≤T.length := by simp [R,rest,S];exact List.length_filter_le _ _
    have eq (j : I) (z : j∈R) : block R r j=block S r j := by
      have n := ((mr j).mp z).2
      simp only [block,R,rest,List.filter_filter]
      apply List.filter_congr
      intro k _
      by_cases e : r k=r j <;> simp [e,n]
    have rb := groupBound R r x y
      (fun j m => by rw [eq j m];exact bal j ((mr j).mp m).1)
      (fun j m k n => neg j ((mr j).mp m).1 k ((mr k).mp n).1)
    have bb := variance (L:=B) i bi (bal i (by simp))
      (fun j m k n => neg j ((mb j).mp m).1 k ((mb k).mp n).1
        (((mb j).mp m).2.trans ((mb k).mp n).2.symm))
    have e : pairing S x y=pairing B x y+pairing R x y := join S _ r i
    change pairing S x y≤0 ∧ (pairing S x y=0 → ∀ j∈S,∀ k∈S,r j=r k → gap x y j k=0)
    have := rb.1;have := bb.1
    constructor
    · grind
    intro t j m k n g
    by_cases u : r j=r i
    · exact bb.2 (by grind) j ((mb j).mpr ⟨m,u⟩) k ((mb k).mpr ⟨n,g.symm.trans u⟩)
    exact rb.2 (by grind) j ((mr j).mpr ⟨m,u⟩) k ((mr k).mpr ⟨n,by grind⟩) g
termination_by L.length
decreasing_by subst L;exact Nat.lt_succ_of_le l

def mean (L : List I) (f : I → K) : K := total L f*(size L)⁻¹
omit [DecidableEq I] in
theorem meanIdentity {L : List I} {i : I} (m : i∈L) (f : I → K) :
    total L f=mean L f * size L := by
  have h : (size L:K)≠0 := by have := sizePos (K:=K) m;grind
  unfold mean;rw [Semiring.mul_assoc,Field.inv_mul_cancel h];grind
#print axioms groupBound
end Frames39.Grouping
