import DirectCases
import Branches
open Batch79 Linear78 Search74 Sparse97 Rebuild77 Chart99 Case101
namespace Check102
set_option maxHeartbeats 3200000

inductive Ticket where
 | linear (p : Proof)
 | stored
 | area (l : Tape)
 deriving Repr

def single (B : DB) (S : List Table) (A : List Input) (z : Disk) (X : Table) :
    Ticket → Bool
 | .linear p => verify 0 z.r z.k X p
 | .stored => decide (X∈S) || listed A z.k z.r X
 | .area l =>
   match decodeTrace l with
   | none => false
   | some (d,t) => accepts B X z.r z.k d t

def rowsOK (B : DB) (S : List Table) (A : List Input) (z : Disk) :
    List Table → List Ticket → Bool
 | [],[] => true
 | x::xs,p::ps => single B S A z x p && rowsOK B S A z xs ps
 | _,_ => false

def diskOK (B : DB) (S : List Table) (A : List Input) (z : Disk) (ps : List Ticket) :=
  rowsOK B S A z (entire z) ps

def catalogOK (B : DB) (S : List Table) (A : List Input) :
    List Disk → List (List Ticket) → Bool
 | [],[] => true
 | z::zs,p::ps => diskOK B S A z p && catalogOK B S A zs ps
 | _,_ => false

def bank (E : Array Entry) : DB := fun j => E[j]?
def goodBank (E : Array Entry) := E.all Entry.accept

theorem bankSafe {E : Array Entry} (a : goodBank E=true) : Checked (bank E) :=
  by
    intro i e h
    unfold bank at h
    have g := Array.getElem?_eq_some_iff.mp h
    obtain ⟨m,rfl⟩ := g
    exact Array.all_eq_true.mp a i m

variable {B : DB} {S : List Table} {A : List Input} {z : Disk} {X : Table}
def Ruled (z : Disk) (X : Table) :=
  (∃p,verify 0 z.r z.k X p=true) ∨ ∀s : Int,0<s → ¬Possible s z.r z.k X

theorem itemSafe (b : Checked B) (c : closed A) (n : X∉S) {p : Ticket}
    (h : single B S A z X p=true) : Ruled z X := by
  cases p with
  | linear w => exact Or.inl ⟨w,h⟩
  | stored =>
    simp only [single, Bool.or_eq_true, decide_eq_true_eq] at h
    exact Or.inr fun _ s => ruled c (h.resolve_left n) s
  | area w =>
    simp only [single] at h
    split at h
    · contradiction
    exact Or.inr fun _ s => Chart99.reject s b h

theorem rowSafe (b : Checked B) (c : closed A) {xs : List Table} {ps : List Ticket}
    (h : rowsOK B S A z xs ps=true) (m : X∈xs) (n : X∉S) : Ruled z X := by
  induction xs generalizing ps with
  | nil => simp at m
  | cons a t ih =>
    cases ps with
    | nil => contradiction
    | cons p q =>
      rw [rowsOK,Bool.and_eq_true] at h
      rcases List.mem_cons.mp m with rfl|e
      · exact itemSafe b c n h.1
      exact ih h.2 e

theorem catalogSafe (b : Checked B) (c : closed A) {D : List Disk} {ps : List (List Ticket)}
    (h : catalogOK B S A D ps=true) (m : z∈D) (x : X∈entire z) (n : X∉S) :
    Ruled z X := by
  induction D generalizing ps with
  | nil => simp at m
  | cons a t ih =>
    cases ps with
    | nil => contradiction
    | cons p q =>
      rw [catalogOK,Bool.and_eq_true] at h
      rcases List.mem_cons.mp m with rfl|e
      · exact rowSafe b c h.1 x n
      exact ih h.2 e

#print axioms bankSafe
#print axioms catalogSafe
end Check102
