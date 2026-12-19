import Known7
import Known8
import ExtraRecords
import SevenBook
import Residue8
open Chart99 Sparse97
namespace Pack104
set_option maxHeartbeats 20000000
set_option maxRecDepth 32768

/- These lists use the zero-based positions in the original archive.
The external trace reader checks that the two request masks are the
projections of the corresponding complete collections of leaf visits. -/
def known := Known7.keys ++ Known8.keys
def request7 := Known7.keys ++ Residue7.keys
def request8 := Known8.keys ++ Residue8.keys
def allRequests := request7 ++ request8

theorem resolved : Counts known 8513 (Known7.mask ||| Known8.mask) :=
  separateKeys Known7.verified Known8.verified (by decide +kernel)

theorem demand7 : Counts request7 1304 Known7.requested :=
  separateKeys Known7.verified Residue7.verified (by decide +kernel)

theorem demand8 : Counts request8 15056 Known8.requested :=
  separateKeys Known8.verified Residue8.verified (by decide +kernel)

theorem allDemand : Counts allRequests 16360 (Known7.requested ||| Known8.requested) :=
  separateKeys demand7 demand8 (by decide +kernel)

theorem classified : Counts (known ++ (Residue7.keys ++ Residue8.keys)) 16360
    (Known7.requested ||| Known8.requested) :=
  separateKeys resolved (separateKeys Residue7.verified Residue8.verified
    (by decide +kernel)) (by decide +kernel)

theorem exactRequests (i : Nat) :
    i∈allRequests ↔ i∈known ∨ i∈Residue7.keys ∨ i∈Residue8.keys := by
  rw [← allDemand.2.2 i,classified.2.2 i,List.mem_append,List.mem_append]

variable {l : Actual} {n b u v a m : Nat} {ks rs : List Nat}

/-- The local lookup is fixed for every discharged request, independently
of both the contents and the domain of the outside database. -/
def Installed (ks : List Nat) (f : DB → DB) :=
  ∀i∈ks,∃e,(∀B,f B i=some e) ∧ ∀x,¬Solution e x

theorem installKeys (h : Certified l n b) (k : Counts ks u a)
    (t : a &&& b=a) (z : a &&& m=0) :
    Installed ks (supply l m) := by
  intro i j
  have c := (k.2.2 i).mpr j
  have d := congrArg (fun q : Nat => q.testBit i) t
  have e := congrArg (fun q : Nat => q.testBit i) z
  simp only [Nat.testBit_and,c,Bool.true_and,Nat.zero_testBit] at d e
  obtain ⟨q,g,w⟩ := lookupExists h d
  exact ⟨q,fun _ => by simp [supply,e,g],w⟩

theorem covered7 : Installed Known7.keys forSeven :=
  installKeys shortProof Known7.verified (by decide +kernel) (by decide +kernel)

/-- This equivalence concerns the bank obligation. The geometric tests
still have to match the appropriate rows at every requested leaf. -/
theorem remainingIff (c : Correct l) (r : Counts rs v m) (ks : List Nat) (B : DB) :
    Required (ks ++ rs) (supply l m B) ↔ Required rs B := by
  constructor
  · intro h i j e g
    apply h i (List.mem_append_right _ j) e
    simp [supply,(r.2.2 i).mpr j,g]
  · exact fun h i _ => supplement c r h i

theorem exactly7 (B : DB) :
    Required request7 (forSeven B) ↔ Required Residue7.keys B :=
  remainingIff shortProof.safe Residue7.verified Known7.keys B

#print axioms allDemand
#print axioms classified
#print axioms covered7
#print axioms exactly7
end Pack104
