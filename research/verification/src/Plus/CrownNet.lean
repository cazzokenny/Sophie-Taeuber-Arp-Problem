import Plus.CrownDelay
import Plus.Simple
open Std Lean.Grind LinearProof
namespace Perim08
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]

/-- Slot 0 denotes the common outer side. Each junction lists the
    horizontal, vertical and diagonal runs. At an east-facing Y the
    horizontal ray goes east, at the opposite Y the vertical ray goes north. -/
structure Node where
  level : Rat
  east : Bool
  horizontal : Nat
  vertical : Nat
  diagonal : Nat
  deriving DecidableEq

def Node.pivot (v : Node) := if v.east then v.horizontal else v.vertical
def Node.next (v : Node) := if v.east then v.vertical else v.horizontal
def Node.slots (v : Node) := [v.pivot,v.next,v.diagonal]
def Node.distinct (v : Node) := v.slots.Nodup

/-- At each T the through-run is continued. Each stem contributes one
    end of an internal run. At a Y all three ends are present.
    The two port maps order a run by the height 2x+y. -/
structure Ends where
  lo : Nat → Option Node
  hi : Nat → Option Node
  increasing : ∀ i a b, lo i=some a → hi i=some b → a.level<b.level

def Meets (E : Ends) (v : Node) :=
  v.distinct ∧ E.lo v.pivot=some v ∧
    ∀s∈v.slots, E.lo s=some v ∨ E.hi s=some v

def Echelon (js : List Node) :=
  (∀v∈js, v.distinct) ∧ js.Pairwise (fun v w => v.pivot∉w.slots)

theorem triangular {E : Ends} {js : List Node} (m : ∀v∈js,Meets E v)
    (o : js.Pairwise (fun v w => v≠w ∧ w.level≤v.level)) : Echelon js := by
  refine ⟨fun v h => (m v h).1,?_⟩
  induction js with
  | nil => exact .nil
  | cons v js ih =>
    obtain ⟨l,h⟩ := List.pairwise_cons.mp o
    refine List.pairwise_cons.mpr ⟨?_,ih (fun w u => m w (List.mem_cons_of_mem _ u)) h⟩
    intro w u g
    have a := (m v (List.mem_cons_self)).2.1
    obtain ⟨r,c⟩ := l w u
    rcases (m w (List.mem_cons_of_mem _ u)).2.2 _ g with e|e
    · rw [a] at e;exact r (Option.some.inj e)
    have t := E.increasing _ _ _ a e
    grind

structure Diagram where
  inner : List Nat
  positive : 0∉inner
  once : inner.Nodup
  ys : List Node
  stems : List Nat
  tiles : List Nat
  faceOnce : tiles.Nodup
  ends : Ends
  incidence : ∀v∈ys, Meets ends v
  order : ys.Pairwise (fun v w => v≠w ∧ w.level≤v.level)
  pairing : (inner++inner).Perm (ys.flatMap Node.slots ++ stems)
  /-- V + n = E + 1 for the disk, after continuing through every T. -/
  disk : 6+ys.length+stems.length+tiles.length=6+inner.length+stems.length+1

def Diagram.slots (g : Diagram) := 0::g.inner
def Diagram.all (g : Diagram) := g.slots.Nodup

theorem Diagram.ordered (g : Diagram) : Echelon g.ys :=
  triangular g.incidence g.order

theorem Diagram.active (g : Diagram) (v : Node) (u : v∈g.ys) :
    ∀s∈v.slots, s∈g.inner := by
  intro s e
  have t := g.pairing.mem_iff.mpr (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨v,u,e⟩))
  simpa using t

theorem Diagram.count (g : Diagram) :
    g.slots.length=g.ys.length+g.tiles.length ∧
      g.ys.length+g.stems.length+2=2*g.tiles.length := by
  have t := g.pairing.length_eq
  have m (l : List Node) : (l.flatMap Node.slots).length=3*l.length := by
    induction l with
    | nil => rfl
    | cons v l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      have s : v.slots.length=3 := rfl
      omega
  rw [List.length_append,List.length_append,m] at t
  have := g.disk
  simp only [slots,List.length_cons];omega
end Perim08
