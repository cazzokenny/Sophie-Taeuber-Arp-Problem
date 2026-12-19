import ReadPacked
import Pilot504
import Pilot775
import Pilot463
import Pilot1012
import Pilot284
import Pilot704
import Pilot214
import Pilot454
import Pilot260
import Pilot765
open Sparse97 Pack104
namespace Close105.PartSeven02
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def records : Actual := ((([raw (504,Proposals.Seven504.record)] ++ [raw (775,Proposals.Seven775.record)]) ++ ([raw (463,Proposals.Seven463.record)] ++ ([raw (1012,Proposals.Seven1012.record)] ++ [raw (284,Proposals.Seven284.record)]))) ++ (([raw (704,Proposals.Seven704.record)] ++ [raw (214,Proposals.Seven214.record)]) ++ ([raw (454,Proposals.Seven454.record)] ++ ([raw (260,Proposals.Seven260.record)] ++ [raw (765,Proposals.Seven765.record)]))))

def mask : Nat := 0x10000000000000000000000000000000000000000000000000000000000080200000000000000100000000000000000000000000000000000000000000000001000000000080400000000000000000000000000000000000000000100000100000000000400000000000000000000000000000000000000000000000000000

theorem verified : Certified records 10 mask :=
  ⟨(correctAppend (correctAppend (correctAppend (Pack104.singleton (r:=(504,Proposals.Seven504.record)) (u:=Proposals.Seven504.instructions) Proposals.Seven504.checked) (Pack104.singleton (r:=(775,Proposals.Seven775.record)) (u:=Proposals.Seven775.instructions) Proposals.Seven775.checked)) (correctAppend (Pack104.singleton (r:=(463,Proposals.Seven463.record)) (u:=Proposals.Seven463.instructions) Proposals.Seven463.checked) (correctAppend (Pack104.singleton (r:=(1012,Proposals.Seven1012.record)) (u:=Proposals.Seven1012.instructions) Proposals.Seven1012.checked) (Pack104.singleton (r:=(284,Proposals.Seven284.record)) (u:=Proposals.Seven284.instructions) Proposals.Seven284.checked)))) (correctAppend (correctAppend (Pack104.singleton (r:=(704,Proposals.Seven704.record)) (u:=Proposals.Seven704.instructions) Proposals.Seven704.checked) (Pack104.singleton (r:=(214,Proposals.Seven214.record)) (u:=Proposals.Seven214.instructions) Proposals.Seven214.checked)) (correctAppend (Pack104.singleton (r:=(454,Proposals.Seven454.record)) (u:=Proposals.Seven454.instructions) Proposals.Seven454.checked) (correctAppend (Pack104.singleton (r:=(260,Proposals.Seven260.record)) (u:=Proposals.Seven260.instructions) Proposals.Seven260.checked) (Pack104.singleton (r:=(765,Proposals.Seven765.record)) (u:=Proposals.Seven765.instructions) Proposals.Seven765.checked))))),
   fromCensus (by decide +kernel)⟩

#print axioms verified
end Close105.PartSeven02
