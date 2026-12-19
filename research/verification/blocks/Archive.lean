import FillRows
open Sparse97
namespace Pack104
set_option maxHeartbeats 2300000

abbrev Actual := List (Nat × Option Entry)
def Correct (l : Actual) :=
  ∀r∈l,∃e,r.2=some e ∧ Excludes e

def ids (l : Actual) := l.map Prod.fst

def insertRows (t : Target) : List Nat → List Frame → Actual
 | i::is',f::fs => (i,some (matrix t f))::insertRows t is' fs
 | _,_ => []

def register : List Target → List (List Frame) → Actual
 | t::ts,l::ls => insertRows t t.keys l ++ register ts ls
 | _,_ => []

theorem correctNil : Correct [] := by simp [Correct]

theorem correctAppend {a b : Actual} (u : Correct a) (v : Correct b) : Correct (a++b) := by
  intro t m
  exact (List.mem_append.mp m).elim (u t) (v t)

theorem idsAppend (a b : Actual) : ids (a++b)=ids a++ids b := by simp [ids]

theorem insertOk {t : Target} (h : bans t.dimension t.selected) (l : List Nat) (fs : List Frame) :
    Correct (insertRows t l fs) := by
  induction l generalizing fs with
  | nil => exact correctNil
  | cons i l ih =>
    cases fs with
    | nil => exact correctNil
    | cons f fs =>
      intro z u
      rw [insertRows] at u
      rcases List.mem_cons.mp u with rfl|a
      · exact ⟨_,rfl,matrixOk h f⟩
      exact ih fs z a

theorem registerOk {l : List Target} (a : Verified l) (fs : List (List Frame)) :
    Correct (register l fs) := by
  induction l generalizing fs with
  | nil => exact correctNil
  | cons t l ih =>
    cases fs with
    | nil => exact correctNil
    | cons f fs =>
      rw [register]
      obtain ⟨h,k⟩ := List.forall_mem_cons.mp a
      exact correctAppend (insertOk h _ _) (ih k fs)

def raw (r : Nat × List Int) : Nat × Option Entry := (r.1,parseEntry r.2)

theorem singleton {r : Nat × List Int} {u : Plan}
    (a : (parseEntry r.2).any (fun e => check e u)=true) : Correct [raw r] := by
  intro z g
  obtain rfl := List.mem_singleton.mp g
  cases v : parseEntry r.2 with
  | none => rw [v] at a;contradiction
  | some e =>
    rw [v] at a
    exact ⟨e,v,excludes (u:=u) a⟩

theorem excludeMember {l : Actual} (g : Correct l) {e : Entry} {i : Nat}
    (m : (i,some e)∈l) : Excludes e := by
  obtain ⟨a,u,f⟩ := g _ m
  have q : e=a := Option.some.inj u
  exact q.symm ▸ f

theorem rejectMember {l : Actual} (g : Correct l) {e : Entry} {i : Nat}
    (m : (i,some e)∈l) (x : Point) : ¬Solution e x :=
  impossible (excludeMember g m) x

/-- A certificate payload may change. Only the ordered area data and
the strict projection, when present, affect this conclusion. -/
def Agrees (e f : Entry) :=
  e.ids=f.ids ∧ e.equations=f.equations ∧ e.strict=f.strict

theorem reuse {e f : Entry} (a : Agrees e f) (h : Excludes e) : Excludes f := by
  obtain ⟨p,q,r⟩ := a
  intro x s
  have t := h x
  simp only [Entry.P,p,q] at t ⊢
  apply t
  intro u
  simp only [Entry.proof,r,Bool.not_eq_true',List.isEmpty_eq_false_iff] at u
  have k : ¬f.strict.isEmpty=true := by simpa using u
  simp only [Entry.proof,p,r,if_neg k] at s ⊢
  exact s (by simp [u])

#print axioms registerOk
#print axioms reuse
end Pack104
