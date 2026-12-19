import Reduction
import WholeDisk
import Endpoints
open Poly Search74 Batch79 Motion94 Mirror95 Chart99 Case101 Sparse97
namespace Check102
set_option maxHeartbeats 5500000
variable {k : Nat} {D : List Disk} {V : List Witness} {B : DB}

/-- One independently replayable block per representative. -/
def Blocks (B : DB) (D : List Disk) (V : List Witness) : Prop :=
  ∀z∈D,∃p,catalogOK B (V.map Witness.X) Batch101.records [z] [p]=true

def Seven (B : DB) := Blocks B basis7 Stabilizer7.cases
def Eight (B : DB) := Blocks B basis8 Stabilizer8.cases

theorem small (b : Checked B) (a : Blocks B D V) : Checks96.SmallTask k D V := by
  intro z m eq X i n
  subst k
  obtain ⟨p,u⟩ := a z m
  rcases catalogSafe b Batch101.all u (List.mem_singleton_self z) i n with w|w
  · exact Or.inl w
  exact Or.inr (Or.inr w)

theorem seven (b : Checked B) (v : Seven B) : ¬Attainable 7 :=
  Checks96.seven (small b v)

theorem eight (b : Checked B) (v : Eight B) : ¬Attainable 8 :=
  Checks96.eight (small b v)

def Final (E : Array Entry) (P Q : List (List Ticket)) :=
  goodBank E &&
  catalogOK (bank E) (Stabilizer7.cases.map Witness.X) Batch101.records basis7 P &&
  catalogOK (bank E) (Stabilizer8.cases.map Witness.X) Batch101.records basis8 Q

theorem blocksOfAll {L : List (List Ticket)}
    (u : catalogOK B (V.map Witness.X) Batch101.records D L=true) :
    Blocks B D V := by
  intro z h
  induction D generalizing L with
  | nil => simp at h
  | cons y t ih =>
    cases L with
    | nil => contradiction
    | cons q w =>
      rw [catalogOK,Bool.and_eq_true] at u
      rcases List.mem_cons.mp h with rfl|g
      · exact ⟨q,by simp [catalogOK,u.1]⟩
      exact ih u.2 g

theorem minimum (b : Checked B) (s : Seven B) (t : Eight B) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 ∧
    ∀j : Int,0<j → (∃ps,Dissection (4788*j) 9 ps) ∧ (∃ps,Dissection (504*j) 9 ps) :=
  Checks96.minimum (small b s) (small b t)

theorem fromBoolean {E : Array Entry} {P Q : List (List Ticket)}
    (h : Final E P Q=true) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 := by
  simp only [Final,Bool.and_eq_true] at h
  have m := minimum (bankSafe h.1.1) (blocksOfAll h.1.2) (blocksOfAll h.2)
  exact ⟨m.1,m.2.1⟩

/-- Alternative pointwise form for future reductions. All 35 literal
tables are discharged here, including both sides of the split examples. -/
def Left (B : DB) (D : List Disk) (V : List Witness) :=
  ∀z∈D,∀X∈entire z,X∉V.map Witness.X → listed Local102.known z.k z.r X=false →
    ∃p,single B (V.map Witness.X) Batch101.records z X p=true

theorem pointwise (b : Checked B) (a : Left B D V) : Checks96.SmallTask k D V := by
  intro z m eq X i n
  subst k
  cases h : listed Local102.known z.k z.r X with
  | true => exact Or.inr (Or.inr fun _ s => ruled Local102.proved h s)
  | false =>
    obtain ⟨_,g⟩ := a z m X i n h
    rcases itemSafe b Batch101.all n g with e|e
    · exact Or.inl e
    exact Or.inr (Or.inr e)

theorem reduced (b : Checked B) (a : Left B basis7 Stabilizer7.cases)
    (c : Left B basis8 Stabilizer8.cases) : (∀k,Attainable k → 9≤k) ∧ Attainable 9 := by
  have m := Checks96.minimum (pointwise b a) (pointwise b c)
  exact ⟨m.1,m.2.1⟩

#print axioms minimum
#print axioms fromBoolean
#print axioms reduced
end Check102
