import SavedTables
import BlockSafety
open Chart99 Sparse97
namespace Pack104
set_option maxHeartbeats 2800000

/-- Use the outside database only on a specified list of keys.
An unrecognized key in the certified part evaluates to none. -/
def supply (l : Actual) (mask : Nat) (B : DB) : DB := fun i =>
  if mask.testBit i then B i else localBank l i

def Required (keys : List Nat) (B : DB) :=
  ∀i∈keys,∀e,B i=some e → Excludes e

def Original (keys : List Nat) (B : DB) :=
  ∀i∈keys,∀e,B i=some e → e.accept=true

variable {l : Actual} {keys : List Nat} {B : DB} {n a : Nat}

theorem oldRule (w : Original keys B) : Required keys B :=
  fun i m e p => legacy (w i m e p)

theorem supplement (v : Correct l) (c : Counts keys n a) (h : Required keys B) :
    Safe (supply l a B) := by
  intro i e p
  unfold supply at p
  split at p
  · exact h i ((c.2.2 i).mp (by assumption)) e p
  exact bankSafe v i e p

def registered (l : Actual) (i : Nat) (e : Entry) :=
  ∃f,(i,some f)∈l ∧ Agrees f e

def Outside (l : Actual) (B : DB) :=
  ∀i e,B i=some e → ¬registered l i e → Excludes e

theorem recognized (c : Correct l) {i : Nat} {e : Entry} (g : registered l i e) :
    Excludes e := by
  obtain ⟨f,m,p⟩ := g
  exact reuse p (excludeMember c m)

theorem ready (c : Correct l) (g : Outside l B) : Safe B := by
  intro i e u
  by_cases h : registered l i e
  · exact recognized c h
  exact g i e u h

theorem coveredBy {e : Entry} {i : Nat} (g : registered l i e) (c : Correct l)
    (x : Point) : ¬Solution e x := impossible (recognized c g) x

theorem findKey {i : Nat} (h : i∈ids l) (c : Correct l) : ∃e,localBank l i=some e := by
  unfold localBank
  cases t : l.find? (fun z => z.1==i) with
  | none =>
    obtain ⟨z,v,p⟩ := List.mem_map.mp h
    have a := List.find?_eq_none.mp t z v
    simp [p] at a
  | some r =>
    obtain ⟨e,u,_⟩ := c _ (List.mem_of_find?_eq_some t)
    exact ⟨e,u⟩

theorem lookupExists {i : Nat} (u : Certified l n a) (g : a.testBit i=true) :
    ∃e,localBank l i=some e ∧ ∀x,¬Solution e x := by
  obtain ⟨e,v⟩ := findKey ((u.count.2.2 i).mp g) u.safe
  exact ⟨e,v,impossible (bankSafe u.safe i e v)⟩

#print axioms supplement
#print axioms ready
#print axioms lookupExists
end Pack104
