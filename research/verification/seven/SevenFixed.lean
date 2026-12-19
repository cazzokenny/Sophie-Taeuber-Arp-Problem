import DropWitness
import ClosedRows
import ExactKeys
open Sparse97 Pack104 Chart99 Poly Check102
namespace Close105
set_option maxHeartbeats 36000000
set_option maxRecDepth 65536

/-- All remaining seven-tile indices, with the same domain as the earlier list. -/
theorem lastKeys (i : Nat) :
    i∈ids ClosedRows.records ↔ i∈Residue7.keys := by
  rw [←ClosedRows.verified.count.2.2 i,←Residue7.verified.2.2 i]
  rfl

def book7 := shortBook ++ compact ClosedRows.records
def mask7 := shortMask ||| Residue7.mask
def sevenDB := localBank book7

theorem certified7 : Certified book7 5422 mask7 :=
  unite shortProof (compactCertified ClosedRows.verified) fresh7

theorem safe7 : Safe sevenDB := bankSafe certified7.safe

/-- Availability and exclusion are proved together. In particular the
    universal implication in Required cannot hold vacuously at a missing key. -/
theorem covers7 : ∀i∈request7,∃e,sevenDB i=some e ∧ ∀x,¬Solution e x := by
  have subset : Known7.requested &&& mask7=Known7.requested := by decide +kernel
  intro i m
  have h := congrArg (fun a : Nat => a.testBit i) subset
  simp only [Nat.testBit_and,(demand7.2.2 i).mpr m,Bool.true_and] at h
  exact lookupExists certified7 h

theorem total7 : Required request7 sevenDB := fun i _ e g => safe7 i e g

theorem noSolution7 {i : Nat} {e : Entry} (u : sevenDB i=some e) (x : Point) :
    ¬Solution e x := impossible (safe7 i e u) x

theorem replay7 {a : Case101.Input} {p : Tape} (h : testInput sevenDB a p=true) :
    Case101.excludes a := linked safe7 h

/-- The only input here is the geometric catalog with its matching traces. -/
theorem seven (s : Seven sevenDB) : ¬Attainable 7 :=
  Checks96.seven (passOrder safe7 s)

#print axioms covers7
#print axioms seven
end Close105
