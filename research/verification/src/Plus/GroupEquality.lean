import Plus.GroupSigns
open Std Lean.Grind
namespace Frames39.Grouping
open Minty Slice
set_option maxHeartbeats 1800000
variable {I K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

variable {D : Support I K} {q : I → K} {r : I → I}

def factorSum (D : Support I K) (q : I → K) := fun i => D.W q i + D.Z q i
def fixedKernel (D : Support I K) (r : I → I) :=
  ∀ q,agrees r (factorSum D q) → agrees r (D.W q) ∧ agrees r (D.Z q)

theorem sumOnto (D : Support I K) (y : I → K) : ∃ q,factorSum D q=y := by
  obtain ⟨H⟩ := D.hasLift
  exact H.model.onto y

theorem nonnegative (D : Support I K) (q t : I → K) :
    0≤pairing D.L (diff (D.W q) (D.W t)) (diff (D.Z q) (D.Z t)) := by
  obtain ⟨H⟩ := D.hasLift
  rw [←D.lw.sub,←D.lz.sub]
  exact H.model.nonnegative _

theorem rigidity (a : products r (D.W q) (D.Z q)) (h : fixedKernel D r) :
    agrees r (D.W q) ∧ agrees r (D.Z q) := by
  classical
  let b := fun i => mean (block D.L r i) (factorSum D q)
  obtain ⟨t,e⟩ := sumOnto D b
  have eq : agrees r (factorSum D t) := by
    rw [e]
    intro i j m;unfold b block;rw [m]
  obtain ⟨f,g⟩ := h t eq
  let x := diff (D.W q) (D.W t)
  let y := diff (D.Z q) (D.Z t)
  have bal (i : I) (m : i∈D.L) : total (block D.L r i) x+total (block D.L r i) y=0 := by
    apply fixedTotal (i:=i) (u:=D.W t) (v:=D.Z t) (x:=D.W q) (y:=D.Z q)
    · simp [block,m]
    · intro j l;exact f j i (of_decide_eq_true (List.mem_filter.mp l).2)
    · intro j l;exact g j i (of_decide_eq_true (List.mem_filter.mp l).2)
    exact congrFun e i
  have neg := groupBound D.L r x y bal (fun i _ j _ l => (fixedGap a f g i j l).1)
  have eq0 : pairing D.L x y=0 := by
    have u := neg.1
    have l : 0≤pairing D.L x y := nonnegative D q t
    grind
  have yes (i j : I) (l : r i=r j) := (fixedGap a f g i j l).2
    (neg.2 eq0 i (D.all i) j (D.all j) l)
  exact ⟨fun i j l => (yes i j l).1,fun i j l => (yes i j l).2⟩
#print axioms rigidity
end Frames39.Grouping
