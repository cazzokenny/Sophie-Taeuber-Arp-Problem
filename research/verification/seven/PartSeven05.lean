import ReadPacked
import Pilot1103
import Pilot732
import Pilot793
import Pilot844
import Pilot777
import Pilot253
import Pilot705
import Pilot888
import Pilot143
import Pilot282
open Sparse97 Pack104
namespace Close105.PartSeven05
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def records : Actual := ((([raw (1103,Proposals.Seven1103.record)] ++ [raw (732,Proposals.Seven732.record)]) ++ ([raw (793,Proposals.Seven793.record)] ++ ([raw (844,Proposals.Seven844.record)] ++ [raw (777,Proposals.Seven777.record)]))) ++ (([raw (253,Proposals.Seven253.record)] ++ [raw (705,Proposals.Seven705.record)]) ++ ([raw (888,Proposals.Seven888.record)] ++ ([raw (143,Proposals.Seven143.record)] ++ [raw (282,Proposals.Seven282.record)]))))

def mask : Nat := 0x800000000000000000000000000000000000000000000000000001000000000010000000000002000200000000001000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000002000000000000000000000000000800000000000000000000000000000000000

theorem verified : Certified records 10 mask :=
  ⟨(correctAppend (correctAppend (correctAppend (Pack104.singleton (r:=(1103,Proposals.Seven1103.record)) (u:=Proposals.Seven1103.instructions) Proposals.Seven1103.checked) (Pack104.singleton (r:=(732,Proposals.Seven732.record)) (u:=Proposals.Seven732.instructions) Proposals.Seven732.checked)) (correctAppend (Pack104.singleton (r:=(793,Proposals.Seven793.record)) (u:=Proposals.Seven793.instructions) Proposals.Seven793.checked) (correctAppend (Pack104.singleton (r:=(844,Proposals.Seven844.record)) (u:=Proposals.Seven844.instructions) Proposals.Seven844.checked) (Pack104.singleton (r:=(777,Proposals.Seven777.record)) (u:=Proposals.Seven777.instructions) Proposals.Seven777.checked)))) (correctAppend (correctAppend (Pack104.singleton (r:=(253,Proposals.Seven253.record)) (u:=Proposals.Seven253.instructions) Proposals.Seven253.checked) (Pack104.singleton (r:=(705,Proposals.Seven705.record)) (u:=Proposals.Seven705.instructions) Proposals.Seven705.checked)) (correctAppend (Pack104.singleton (r:=(888,Proposals.Seven888.record)) (u:=Proposals.Seven888.instructions) Proposals.Seven888.checked) (correctAppend (Pack104.singleton (r:=(143,Proposals.Seven143.record)) (u:=Proposals.Seven143.instructions) Proposals.Seven143.checked) (Pack104.singleton (r:=(282,Proposals.Seven282.record)) (u:=Proposals.Seven282.instructions) Proposals.Seven282.checked))))),
   fromCensus (by decide +kernel)⟩

#print axioms verified
end Close105.PartSeven05
