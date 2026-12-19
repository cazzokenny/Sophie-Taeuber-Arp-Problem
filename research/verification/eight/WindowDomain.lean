import CombinedRows
import StillEight
import FixedTask
open Sparse97 Pack104 Chart99
namespace Filter106
set_option maxHeartbeats 90000000
set_option maxRecDepth 131072

def closed8 := Close105.closed8 ++ ids NewEight.records
def mask8 := Close105.mask8 ||| NewEight.mask
def closed := request7 ++ closed8
def knownMask := Known7.requested ||| mask8

theorem progress : Counts (ids NewEight.records ++ StillEight.keys) 6126 Close105.Remaining8.mask :=
  separateKeys NewEight.verified.count StillEight.verified (by decide +kernel)

theorem accounting8 : Counts closed8 10681 mask8 :=
  separateKeys Close105.accounting8 NewEight.verified.count (by decide +kernel)

theorem accounting : Counts closed 11985 knownMask :=
  separateKeys demand7 accounting8 (by decide +kernel)

theorem split8 : Counts (closed8 ++ StillEight.keys) 15056 Known8.requested :=
  separateKeys accounting8 StillEight.verified (by decide +kernel)

theorem asked : Counts (closed ++ StillEight.keys) 16360
    (Known7.requested ||| Known8.requested) :=
  separateKeys accounting StillEight.verified (by decide +kernel)

theorem partition (i : Nat) :
    i∈allRequests ↔ i∈closed ∨ i∈StillEight.keys := by
  rw [←allDemand.2.2 i,asked.2.2 i,List.mem_append]

theorem archive : Counts (closed ++ ExtraRecords.keys) 12005 CombinedRows.mask :=
  separateKeys accounting ExtraRecords.verified (by decide +kernel)

theorem domain (i : Nat) :
    i∈ids CombinedRows.records ↔ i∈closed ∨ i∈ExtraRecords.keys := by
  rw [←CombinedRows.verified.count.2.2 i,archive.2.2 i,List.mem_append]

theorem distinct : CombinedRows.mask &&& StillEight.mask=0 := by decide +kernel

theorem absent (i : Nat) (g : i∈StillEight.keys) : i∉ids CombinedRows.records := by
  intro h
  have e := congrArg (fun a : Nat => a.testBit i) distinct
  simp [Nat.testBit_and,(CombinedRows.verified.count.2.2 i).mpr h,
    (StillEight.verified.2.2 i).mpr g] at e

theorem exactGap (i : Nat) :
    i∈StillEight.keys ↔ i∈allRequests ∧ i∉ids CombinedRows.records := by
  constructor
  · exact fun h => ⟨(partition i).mpr (Or.inr h),absent i h⟩
  intro h
  exact ((partition i).mp h.1).resolve_left fun g => h.2 ((domain i).mpr (Or.inl g))

theorem available {i : Nat} (h : i∈closed) :
    ∃e,localBank CombinedRows.records i=some e ∧ ∀x,¬Solution e x :=
  lookupExists CombinedRows.verified
    ((CombinedRows.verified.count.2.2 i).mpr ((domain i).mpr (Or.inl h)))

#print axioms exactGap
#print axioms available
end Filter106
