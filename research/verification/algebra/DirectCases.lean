import TwinTest
open Linear78 Search74 Rebuild77
namespace Case101
open Chart99 Lock100 Sparse97
set_option maxHeartbeats 2400000

structure Input where
  k : Nat
  r : Nat
  disk : Nat
  ordinal : Nat
  X : Table
  deriving Repr,DecidableEq

def fromTwin (a : Input) (l : Tape) :=
 match decodePair l with
 | none => false
 | some (d,b) => Lock100.verify a.X a.r a.k d b

def emptyDB : DB := fun _ => none
def fromCut (a : Input) (l : Tape) :=
 match decodeTrace l with
 | none => false
 | some (d,b) => Chart99.accepts emptyDB a.X a.r a.k d b

def excludes (a : Input) := ∀s : Int,0<s → ¬Possible s a.r a.k a.X
def closed (l : List Input) := ∀a∈l,excludes a

theorem twin {a : Input} {l : Tape} (e : fromTwin a l=true) : excludes a := by
  unfold fromTwin at e;split at e
  · contradiction
  exact fun _ h => rejected h e

theorem cut {a : Input} {l : Tape} (e : fromCut a l=true) : excludes a := by
  unfold fromCut at e;split at e
  · contradiction
  have b : Checked emptyDB := by simp [Checked,emptyDB]
  exact fun _ h => Chart99.reject h b e

theorem closedCons {a : Input} {l : List Input} (u : excludes a) (v : closed l) :
    closed (a::l) := List.forall_mem_cons.mpr ⟨u,v⟩

def listed (l : List Input) (k r : Nat) (X : Table) :=
  l.any fun a => decide (a.k=k ∧ a.r=r ∧ a.X=X)

theorem ruled {l : List Input} {k r : Nat} {X : Table}
    (e : closed l) (t : listed l k r X=true) {s : Int} (h : 0<s) : ¬Possible s r k X := by
  obtain ⟨a,u,v⟩ := List.any_eq_true.mp t
  obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true v
  exact e _ u _ h

#print axioms twin
#print axioms cut
end Case101
