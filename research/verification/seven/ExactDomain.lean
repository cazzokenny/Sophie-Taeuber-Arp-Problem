import LatestRows
import OpenEight
import Remaining8
import SevenFixed
import ResidualTask
open Sparse97 Pack104 Chart99
namespace Close105
set_option maxHeartbeats 90000000
set_option maxRecDepth 131072

def closed8 := Known8.keys ++ ids EightRows.records
def mask8 := Known8.mask ||| EightRows.mask
def closed := request7 ++ closed8
def knownMask := Known7.requested ||| mask8

theorem afterFive : Counts (ids AddedRows.records ++ OpenEight.keys) 7687 Residue8.mask :=
  separateKeys AddedRows.verified.count OpenEight.verified (by decide +kernel)

theorem afterSix : Counts (ids LateEight.records ++ Remaining8.keys) 6702 OpenEight.mask :=
  separateKeys LateEight.verified.count Remaining8.verified (by decide +kernel)

theorem newEight : Counts (ids EightRows.records ++ Remaining8.keys) 7687 Residue8.mask :=
  separateKeys EightRows.verified.count Remaining8.verified (by decide +kernel)

theorem accounting8 : Counts closed8 8930 mask8 :=
  separateKeys Known8.verified EightRows.verified.count (by decide +kernel)

theorem accounting : Counts closed 10234 knownMask :=
  separateKeys demand7 accounting8 (by decide +kernel)

theorem split8 : Counts (closed8 ++ Remaining8.keys) 15056 Known8.requested :=
  separateKeys accounting8 Remaining8.verified (by decide +kernel)

theorem asked : Counts (closed ++ Remaining8.keys) 16360
    (Known7.requested ||| Known8.requested) :=
  separateKeys accounting Remaining8.verified (by decide +kernel)

theorem partition (i : Nat) :
    i∈allRequests ↔ i∈closed ∨ i∈Remaining8.keys := by
  rw [←allDemand.2.2 i,asked.2.2 i,List.mem_append]

theorem archive : Counts (closed ++ ExtraRecords.keys) 10254 LatestRows.mask :=
  separateKeys accounting ExtraRecords.verified (by decide +kernel)

theorem domain (i : Nat) :
    i∈ids LatestRows.records ↔ i∈closed ∨ i∈ExtraRecords.keys := by
  rw [←LatestRows.verified.count.2.2 i,archive.2.2 i,List.mem_append]

theorem distinct : LatestRows.mask &&& Remaining8.mask=0 := by decide +kernel

theorem absent (i : Nat) (g : i∈Remaining8.keys) : i∉ids LatestRows.records := by
  intro h
  have e := congrArg (fun a : Nat => a.testBit i) distinct
  simp [Nat.testBit_and,(LatestRows.verified.count.2.2 i).mpr h,
    (Remaining8.verified.2.2 i).mpr g] at e

theorem exactGap (i : Nat) :
    i∈Remaining8.keys ↔ i∈allRequests ∧ i∉ids LatestRows.records := by
  constructor
  · exact fun h => ⟨(partition i).mpr (Or.inr h),absent i h⟩
  intro h
  exact ((partition i).mp h.1).resolve_left fun g => h.2 ((domain i).mpr (Or.inl g))

theorem available {i : Nat} (h : i∈closed) :
    ∃e,localBank LatestRows.records i=some e ∧ ∀x,¬Solution e x :=
  lookupExists LatestRows.verified
    ((LatestRows.verified.count.2.2 i).mpr ((domain i).mpr (Or.inl h)))

#print axioms exactGap
#print axioms available
end Close105
