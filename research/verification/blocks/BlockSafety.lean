import TraceSafety
open Poly Batch79 Linear78 Search74 Rebuild77 Chart99 Case101 Check102
open Motion94 Mirror95
namespace Pack104
set_option maxHeartbeats 5500000
variable {k : Nat} {D : List Disk} {V : List Witness}
variable {B : DB} {S : List Table} {A : List Input} {z : Disk} {X : Table}

theorem passItem (b : Safe B) (c : closed A) (n : X∉S) {p : Ticket}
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
    exact Or.inr fun _ s => excludeTrace s b h

theorem passRow (b : Safe B) (c : closed A) {xs : List Table} {ps : List Ticket}
    (h : rowsOK B S A z xs ps=true) (m : X∈xs) (n : X∉S) : Ruled z X := by
  induction xs generalizing ps with
  | nil => simp at m
  | cons a t ih =>
    cases ps with
    | nil => contradiction
    | cons p q =>
      rw [rowsOK,Bool.and_eq_true] at h
      rcases List.mem_cons.mp m with rfl|e
      · exact passItem b c n h.1
      exact ih h.2 e

theorem passCatalog (b : Safe B) (c : closed A) {D : List Disk} {ps : List (List Ticket)}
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
      · exact passRow b c h.1 x n
      exact ih h.2 e

theorem passOrder (b : Safe B) (a : Blocks B D V) : Checks96.SmallTask k D V := by
  intro z m eq X i n
  subst k
  obtain ⟨p,u⟩ := a z m
  rcases passCatalog b Batch101.all u (List.mem_singleton_self z) i n with w|w
  · exact Or.inl w
  exact Or.inr (Or.inr w)

theorem passRemaining (b : Safe B) (a : Left B D V) : Checks96.SmallTask k D V := by
  intro z m eq X i n
  subst k
  cases h : listed Local102.known z.k z.r X with
  | true => exact Or.inr (Or.inr fun _ s => ruled Local102.proved h s)
  | false =>
    obtain ⟨_,g⟩ := a z m X i n h
    rcases passItem b Batch101.all n g with e|e
    · exact Or.inl e
    exact Or.inr (Or.inr e)

theorem both (b : Safe B) (s : Seven B) (t : Eight B) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 ∧
    ∀j : Int,0<j → (∃ps,Dissection (4788*j) 9 ps) ∧ (∃ps,Dissection (504*j) 9 ps) :=
  Checks96.minimum (passOrder b s) (passOrder b t)

#print axioms both
#print axioms passRemaining
end Pack104
