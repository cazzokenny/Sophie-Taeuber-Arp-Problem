import Plus.StepVizProjection
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

abbrev Face := Fin 25
abbrev Slot := Face × Bool
abbrev Board (K : Type) := Vec Slot K

def faces := List.finRange 25
def slots : List Slot := faces.map (fun i => (i,false)) ++ faces.map (fun i => (i,true))

theorem allFaces (i : Face) : i∈faces := List.mem_finRange i
theorem allSlots (i : Slot) : i∈slots := by
  obtain ⟨i,b⟩ := i;cases b <;> simp [slots,allFaces]
theorem faceOnce : faces.Nodup := by decide +kernel
theorem slotOnce : slots.Nodup := by decide +kernel
theorem slotCount : slots.length=50 := by decide +kernel

structure Grouping where
  r : Face → Face
  repeatRef : ∀ i,r (r i)=r i
  outer : ∀ i,r i=0 ↔ i=0
  swap : Face → Bool

variable {K : Type} [Field K]
theorem totalConst {I : Type} (L : List I) (z : K) :
    total L (fun _ => z)=(L.length:K)*z := by
  induction L with
  | nil => simp [total];grind
  | cons a L ih => simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *;grind

theorem totalFilter {I : Type} (L : List I) (p : I → Bool) (f : I → K) :
    total (L.filter p) f=total L (fun i => if p i then f i else 0) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.filter_cons];split <;>
      simp_all only [total,List.map_cons,List.sum_cons,if_true] <;> grind

def flip (x : Board K) : Board K := fun ⟨i,b⟩ => x (i,!b)
def aligns (u : Face → Bool) (x : Board K) (i : Face) (b : Bool) := x (i,b ^^ u i)
def metricB (x y : Board K) :=
  total faces (fun i => x (i,false)*y (i,true)+x (i,true)*y (i,false))

theorem metricLinear (x y z : Board K) (a : K) :
    metricB (plus x a y) z=metricB x z+a*metricB y z := by
  unfold metricB;rw [←mulSum,←addSum]
  apply sumEq;intro i _;unfold plus;grind

theorem metricComm (x y : Board K) : metricB x y=metricB y x := by
  apply sumEq;intro i _;grind

def pairing (K : Type) [Field K] : Metric Slot K where
  B := metricB
  left z x y a := metricLinear x y z a
  right z x y a := by rw [metricComm,metricLinear,metricComm x,metricComm y]
  sep := by
    intro x h v
    obtain ⟨i,b⟩ := v
    let y : Board K := fun ⟨j,c⟩ => if j=i ∧ c=(!b) then 1 else 0
    have e : metricB x y=x (i,b) := by
      rw [←oneSum faceOnce (allFaces i) (fun j => x (j,b))]
      apply sumEq;intro j _
      cases b <;> by_cases g : j=i <;> simp [y,g] <;> grind
    exact e.symm.trans (h y)

namespace Grouping
variable (G : Grouping)
def refs := faces.filter (fun i => decide (G.r i=i))
def members (a : Face) := faces.filter (fun i => decide (G.r i=a))
def count := G.refs.length-1

theorem inRefs (i : Face) : i∈G.refs ↔ G.r i=i := by simp [refs,allFaces]
theorem representative (i : Face) : G.r i∈G.refs := (G.inRefs _).mpr (G.repeatRef _)
theorem inMembers (i a : Face) : i∈G.members a ↔ G.r i=a := by simp [members,allFaces]

theorem once : G.refs.Nodup := List.filter_sublist.nodup faceOnce

theorem regroup (f : Face → K) :
    total G.refs (fun a => total (G.members a) f)=total faces f := by
  unfold members
  simp only [totalFilter,decide_eq_true_eq]
  rw [crossSum G.refs faces (fun a i => if G.r i=a then f i else 0)]
  apply sumEq;intro i _
  simpa only [eq_comm] using oneSum G.once (G.representative i) (fun _ => f i)

end Grouping
end Frame09
