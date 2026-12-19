import Subsystem
open Sparse97
namespace Pack104
set_option maxHeartbeats 2300000
attribute [local simp] Rat.add_zero Rat.zero_add

/- Pull a smaller system back along an arbitrary polynomial map.
No rank, invertibility or surjectivity test is required. -/
def transformed (e : Entry) (Y : Rows) :=
  e.equations.map fun c => dot c (upper (e.ids.map (fetch Y) ++ [const 1]))

theorem pullValue (x : Point) (Y : Rows) (I : List Nat) (c : List Int) :
    val x (dot c (upper (I.map (fetch Y) ++ [const 1]))) =
    val (fun j => val x (fetch Y j)) (quad I c) := by
  rw [dotVal,upperVal,quadVal]
  simp [variables,List.map_map,Function.comp_def]

theorem pullBan {e : Entry} (g : Excludes e) (a : e.strict=[]) (Y : Rows) (x : Point) :
    ¬zeroAt x (transformed e Y) := by
  intro h
  apply g (fun j => val x (fetch Y j)) (by simp [Entry.proof,a])
  intro p u
  obtain ⟨c,k,rfl⟩ := List.mem_map.mp u
  rw [←pullValue]
  exact h _ (List.mem_map_of_mem k)

structure Instance where
  target : Target
  change : List (List Int)

def instanceOK (e : Entry) (t : Instance) :=
  let n := t.target.dimension
  decide (transformed e (t.change.map (affine (List.range n))) = indexed n t.target.selected)

def familyOK (e : Entry) (l : List Instance) :=
  e.strict.isEmpty && l.all (instanceOK e)

theorem family {e : Entry} {l : List Instance} (v : Excludes e) (t : familyOK e l=true) :
    Verified (l.map Instance.target) := by
  simp only [familyOK,Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true] at t
  intro a u
  obtain ⟨r,b,rfl⟩ := List.mem_map.mp u
  have g := t.2 r b
  simp only [instanceOK,decide_eq_true_eq] at g
  intro x
  rw [←g]
  exact pullBan v t.1 _ _

theorem compressed {e : Entry} {u : Plan} {l : List Instance}
    (a : check e u=true) (v : familyOK e l=true) :
    Verified (l.map Instance.target) := family (excludes a) v

#print axioms compressed
end Pack104
