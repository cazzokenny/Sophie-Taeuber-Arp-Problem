import WorkedTriple
import FullRecords
import ExactKeys
import Residue8
import SignedTables
open Poly Search74 Batch79 Motion94 Mirror95 Chart99 Case101 Check102
namespace Pack104
set_option maxHeartbeats 18000000
variable {B C : DB} {k : Nat} {D : List Disk} {V : List Witness}

theorem fresh8 : FullRecords.mask &&& Residue8.mask=0 := by decide +kernel

theorem distinctResidues : Residue7.mask &&& Residue8.mask=0 := by decide +kernel

theorem outstanding : Counts (Residue7.keys ++ Residue8.keys) 7847
    (Residue7.mask ||| Residue8.mask) :=
  separateKeys Residue7.verified Residue8.verified distinctResidues

theorem available {i : Nat} (h : FullRecords.mask.testBit i=true) :
    ∃e,localBank FullRecords.records i=some e ∧ ∀x,¬Sparse97.Solution e x :=
  lookupExists FullRecords.verified h

def forEight (C : DB) := supply FullRecords.records Residue8.mask C

theorem archiveBreakdown : Counts (known ++ ExtraRecords.keys) 8533 FullRecords.mask :=
  separateKeys resolved ExtraRecords.verified (by decide +kernel)

theorem usedArchive (i : Nat) :
    i∈ids FullRecords.records ↔ i∈known ∨ i∈ExtraRecords.keys := by
  rw [← FullRecords.verified.count.2.2 i,archiveBreakdown.2.2 i,List.mem_append]

theorem knownAvailable : ∀i∈known,
    ∃e,localBank FullRecords.records i=some e ∧ ∀x,¬Sparse97.Solution e x := by
  intro i g
  exact available ((archiveBreakdown.2.2 i).mpr (List.mem_append_left _ g))

theorem covered8 : Installed Known8.keys forEight :=
  installKeys FullRecords.verified Known8.verified (by decide +kernel) (by decide +kernel)

theorem exactly8 (B : DB) :
    Required request8 (forEight B) ↔ Required Residue8.keys B :=
  remainingIff FullRecords.verified.safe Residue8.verified Known8.keys B

theorem exactBank (B C : DB) :
    (Required request7 (forSeven B) ∧ Required request8 (forEight C)) ↔
    (Required Residue7.keys B ∧ Required Residue8.keys C) :=
  and_congr (exactly7 B) (exactly8 C)

theorem eightReady (h : Required Residue8.keys C) : Safe (forEight C) :=
  supplement FullRecords.verified.safe Residue8.verified h

theorem eight (h : Required Residue8.keys C) (t : Eight (forEight C)) :
    ¬Attainable 8 := Checks96.eight (passOrder (eightReady h) t)

/-- The residual checks are confined to two explicit, disjoint lists.
Whole-block acceptance still demands every direction in every disk. -/
theorem minimum (g : Required Residue7.keys B) (h : Required Residue8.keys C)
    (s : Seven (forSeven B)) (t : Eight (forEight C)) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 ∧
    ∀j : Int,0<j → (∃ps,Dissection (4788*j) 9 ps) ∧ (∃ps,Dissection (504*j) 9 ps) :=
  Checks96.minimum (passOrder (sevenReady g) s) (passOrder (eightReady h) t)

theorem original (g : Original Residue7.keys B) (h : Original Residue8.keys C)
    (s : Seven (forSeven B)) (t : Eight (forEight C)) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 := by
  have r := minimum (oldRule g) (oldRule h) s t
  exact ⟨r.1,r.2.1⟩

def Rest (B : DB) (D : List Disk) (V : List Witness) :=
  ∀z∈D,∀X∈entire z,X∉V.map Witness.X → listed SignedTables.all z.k z.r X=false →
    ∃p,single B (V.map Witness.X) Batch101.records z X p=true

theorem restOk (b : Safe B) (a : Rest B D V) : Checks96.SmallTask k D V := by
  intro z m eq X i n
  subst k
  cases h : listed SignedTables.all z.k z.r X with
  | true => exact Or.inr (Or.inr fun _ s => ruled SignedTables.verified h s)
  | false =>
    obtain ⟨_,p⟩ := a z m X i n h
    rcases passItem b Batch101.all n p with w|w
    · exact Or.inl w
    exact Or.inr (Or.inr w)

theorem pointwise (g : Required Residue7.keys B) (h : Required Residue8.keys C)
    (s : Rest (forSeven B) basis7 Stabilizer7.cases)
    (t : Rest (forEight C) basis8 Stabilizer8.cases) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 := by
  have v := Checks96.minimum (restOk (sevenReady g) s) (restOk (eightReady h) t)
  exact ⟨v.1,v.2.1⟩

theorem unchangedBank (g : Outside FullRecords.records B) (s : Seven B) (t : Eight B) :
    (∀k,Attainable k → 9≤k) ∧ Attainable 9 := by
  have v := both (ready FullRecords.verified.safe g) s t
  exact ⟨v.1,v.2.1⟩

#print axioms minimum
#print axioms pointwise
#print axioms available
end Pack104
