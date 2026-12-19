import DirectCases
open Sparse97 Chart99 Case101
namespace Local102
set_option maxHeartbeats 2500000
abbrev Store := List (Nat × Tape)

def good (A : Store) := A.all fun r => (parseEntry r.2).any Entry.accept

def lookup (A : Store) : DB := fun i => do
 let r ← A.find? (fun z => z.1==i)
 parseEntry r.2

theorem ready {A : Store} (a : good A=true) : Checked (lookup A) := by
  intro i e h
  unfold lookup at h
  cases z : A.find? (fun t => t.1==i) with
  | none => simp [z] at h
  | some u =>
    have j := List.all_eq_true.mp a u (List.mem_of_find?_eq_some z)
    have k : parseEntry u.2=some e := by simpa [z] using h
    simpa [k] using j

def test (a : Input) (l : Tape) (A : Store) :=
 good A && match decodeTrace l with
 | none => false
 | some (d,t) => accepts (lookup A) a.X a.r a.k d t

theorem sound {a : Input} {l : Tape} {A : Store} (h : test a l A=true) :
    excludes a := by
  obtain ⟨r,t⟩ := (Bool.and_eq_true _ _).mp h
  split at t
  · contradiction
  exact fun _ z => Chart99.reject z (ready r) t

#print axioms sound
end Local102
