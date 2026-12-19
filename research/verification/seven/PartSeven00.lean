import ReadPacked
import Pilot371
import Pilot469
import Pilot461
import Pilot462
import Pilot443
import Pilot441
import Pilot457
import Pilot259
import Pilot496
import Pilot458
open Sparse97 Pack104
namespace Close105.PartSeven00
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def records : Actual := ((([raw (371,Proposals.Seven371.record)] ++ [raw (469,Proposals.Seven469.record)]) ++ ([raw (461,Proposals.Seven461.record)] ++ ([raw (462,Proposals.Seven462.record)] ++ [raw (443,Proposals.Seven443.record)]))) ++ (([raw (441,Proposals.Seven441.record)] ++ [raw (457,Proposals.Seven457.record)]) ++ ([raw (259,Proposals.Seven259.record)] ++ ([raw (496,Proposals.Seven496.record)] ++ [raw (458,Proposals.Seven458.record)]))))

def mask : Nat := 0x10000002066000a00000000000000000800000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000

theorem verified : Certified records 10 mask :=
  ⟨(correctAppend (correctAppend (correctAppend (Pack104.singleton (r:=(371,Proposals.Seven371.record)) (u:=Proposals.Seven371.instructions) Proposals.Seven371.checked) (Pack104.singleton (r:=(469,Proposals.Seven469.record)) (u:=Proposals.Seven469.instructions) Proposals.Seven469.checked)) (correctAppend (Pack104.singleton (r:=(461,Proposals.Seven461.record)) (u:=Proposals.Seven461.instructions) Proposals.Seven461.checked) (correctAppend (Pack104.singleton (r:=(462,Proposals.Seven462.record)) (u:=Proposals.Seven462.instructions) Proposals.Seven462.checked) (Pack104.singleton (r:=(443,Proposals.Seven443.record)) (u:=Proposals.Seven443.instructions) Proposals.Seven443.checked)))) (correctAppend (correctAppend (Pack104.singleton (r:=(441,Proposals.Seven441.record)) (u:=Proposals.Seven441.instructions) Proposals.Seven441.checked) (Pack104.singleton (r:=(457,Proposals.Seven457.record)) (u:=Proposals.Seven457.instructions) Proposals.Seven457.checked)) (correctAppend (Pack104.singleton (r:=(259,Proposals.Seven259.record)) (u:=Proposals.Seven259.instructions) Proposals.Seven259.checked) (correctAppend (Pack104.singleton (r:=(496,Proposals.Seven496.record)) (u:=Proposals.Seven496.instructions) Proposals.Seven496.checked) (Pack104.singleton (r:=(458,Proposals.Seven458.record)) (u:=Proposals.Seven458.instructions) Proposals.Seven458.checked))))),
   fromCensus (by decide +kernel)⟩

#print axioms verified
end Close105.PartSeven00
