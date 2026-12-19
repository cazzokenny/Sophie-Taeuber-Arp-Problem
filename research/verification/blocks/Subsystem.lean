import PackedHorner
open Sparse97
namespace Pack104
set_option maxHeartbeats 1900000

/- A subset may contain the omitted last area equation. Only a
consequence of the input is added, so no independence is needed. -/
abbrev Equations := List (List Int)
structure Target where
  keys : List Nat
  dimension : Nat
  selected : Equations

def indexed (n : Nat) (A : Equations) := rows (List.range n) A
def bans (n : Nat) (A : Equations) := ∀x,¬zeroAt x (indexed n A)
def Verified (l : List Target) := ∀a∈l,bans a.dimension a.selected
def keysOf (l : List Target) := l.flatMap Target.keys

def coordinates (I : List Nat) (x : Point) : Point := fun j => x (I[j]?.getD 0)

def extra (P : Rows) := scale (-1) [] (join P)
def closure (P : Rows) := P ++ [extra P]

def Matches (t : Target) (i : Nat) (e : Entry) :=
  i∈t.keys ∧ e.ids.length=t.dimension ∧
    ∀p∈indexed t.dimension t.selected,p∈closure (indexed t.dimension e.equations)

def Contains (l : List Target) (i : Nat) (e : Entry) := ∃t∈l,Matches t i e

variable {x : Point} {P : Rows} {I : List Nat} {A : Equations} {i n : Nat}
variable {e : Entry} {a b : List Target}

theorem coordinatesEq (x : Point) (I : List Nat) :
    variables (List.range I.length) (coordinates I x)=variables I x := by
  unfold variables
  congr 1
  apply List.ext_getElem (by simp)
  intro i _ h
  have p : i<I.length := by simpa using h
  simp [coordinates,p]

theorem indexedZero (h : zeroAt x (rows I A)) :
    zeroAt (coordinates I x) (indexed I.length A) := by
  simp only [zeroAt,indexed,rows,List.forall_mem_map,quadVal,coordinatesEq] at h ⊢
  exact h

theorem joinZero (h : zeroAt x P) : val x (join P)=0 := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨f,g⟩ := List.forall_mem_cons.mp h
    rw [join,addValue,f,ih g,Rat.add_zero]

theorem closedZero (h : zeroAt x P) : zeroAt x (closure P) := by
  unfold zeroAt closure
  rw [List.forall_mem_append]
  exact ⟨h,by simp [extra,joinZero h]⟩

theorem matched (v : Verified a) (s : Contains a i e) : Excludes e := by
  obtain ⟨t,m,_,l,h⟩ := s
  intro x _ g
  have w : zeroAt (coordinates e.ids x) (indexed e.ids.length e.equations) := indexedZero g
  rw [l] at w
  exact v t m _ (fun p u => closedZero w p (h p u))

theorem append (u : Verified a) (v : Verified b) : Verified (a++b) := by
  intro t m
  exact (List.mem_append.mp m).elim (u t) (v t)

theorem keyAppend (a b : List Target) : keysOf (a++b)=keysOf a++keysOf b := by
  simp [keysOf]

theorem keyOf (s : Contains a i e) : i∈keysOf a := by
  obtain ⟨t,h,u⟩ := s
  exact List.mem_flatMap.mpr ⟨t,h,u.1⟩

#print axioms matched
end Pack104
