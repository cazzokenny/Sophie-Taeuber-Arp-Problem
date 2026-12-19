import ReadPacked
import Pilot141
import Pilot471
import Pilot478
import Pilot273
import Pilot149
import Pilot291
import Pilot236
import Pilot700
import Pilot189
import Pilot354
open Sparse97 Pack104
namespace Close105.PartSeven04
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def records : Actual := ((([raw (141,Proposals.Seven141.record)] ++ [raw (471,Proposals.Seven471.record)]) ++ ([raw (478,Proposals.Seven478.record)] ++ ([raw (273,Proposals.Seven273.record)] ++ [raw (149,Proposals.Seven149.record)]))) ++ (([raw (291,Proposals.Seven291.record)] ++ [raw (236,Proposals.Seven236.record)]) ++ ([raw (700,Proposals.Seven700.record)] ++ ([raw (189,Proposals.Seven189.record)] ++ [raw (354,Proposals.Seven354.record)]))))

def mask : Nat := 0x10000000000000000000000000000000000000000000000000000000408000000000000000000000000000040000000000000008000200000000100000000000200000000020200000000000000000000000000000000000

theorem verified : Certified records 10 mask :=
  ⟨(correctAppend (correctAppend (correctAppend (Pack104.singleton (r:=(141,Proposals.Seven141.record)) (u:=Proposals.Seven141.instructions) Proposals.Seven141.checked) (Pack104.singleton (r:=(471,Proposals.Seven471.record)) (u:=Proposals.Seven471.instructions) Proposals.Seven471.checked)) (correctAppend (Pack104.singleton (r:=(478,Proposals.Seven478.record)) (u:=Proposals.Seven478.instructions) Proposals.Seven478.checked) (correctAppend (Pack104.singleton (r:=(273,Proposals.Seven273.record)) (u:=Proposals.Seven273.instructions) Proposals.Seven273.checked) (Pack104.singleton (r:=(149,Proposals.Seven149.record)) (u:=Proposals.Seven149.instructions) Proposals.Seven149.checked)))) (correctAppend (correctAppend (Pack104.singleton (r:=(291,Proposals.Seven291.record)) (u:=Proposals.Seven291.instructions) Proposals.Seven291.checked) (Pack104.singleton (r:=(236,Proposals.Seven236.record)) (u:=Proposals.Seven236.instructions) Proposals.Seven236.checked)) (correctAppend (Pack104.singleton (r:=(700,Proposals.Seven700.record)) (u:=Proposals.Seven700.instructions) Proposals.Seven700.checked) (correctAppend (Pack104.singleton (r:=(189,Proposals.Seven189.record)) (u:=Proposals.Seven189.instructions) Proposals.Seven189.checked) (Pack104.singleton (r:=(354,Proposals.Seven354.record)) (u:=Proposals.Seven354.instructions) Proposals.Seven354.checked))))),
   fromCensus (by decide +kernel)⟩

#print axioms verified
end Close105.PartSeven04
