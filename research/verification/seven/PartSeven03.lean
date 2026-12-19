import ReadPacked
import Pilot144
import Pilot1010
import Pilot283
import Pilot152
import Pilot258
import Pilot361
import Pilot485
import Pilot736
import Pilot703
import Pilot163
open Sparse97 Pack104
namespace Close105.PartSeven03
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def records : Actual := ((([raw (144,Proposals.Seven144.record)] ++ [raw (1010,Proposals.Seven1010.record)]) ++ ([raw (283,Proposals.Seven283.record)] ++ ([raw (152,Proposals.Seven152.record)] ++ [raw (258,Proposals.Seven258.record)]))) ++ (([raw (361,Proposals.Seven361.record)] ++ [raw (485,Proposals.Seven485.record)]) ++ ([raw (736,Proposals.Seven736.record)] ++ ([raw (703,Proposals.Seven703.record)] ++ [raw (163,Proposals.Seven163.record)]))))

def mask : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000010000000080000000000000000000000000000000000000000000000000000020000000000000000000000000000002000000000000000000080000040000000000000000000000080101000000000000000000000000000000000000

theorem verified : Certified records 10 mask :=
  ⟨(correctAppend (correctAppend (correctAppend (Pack104.singleton (r:=(144,Proposals.Seven144.record)) (u:=Proposals.Seven144.instructions) Proposals.Seven144.checked) (Pack104.singleton (r:=(1010,Proposals.Seven1010.record)) (u:=Proposals.Seven1010.instructions) Proposals.Seven1010.checked)) (correctAppend (Pack104.singleton (r:=(283,Proposals.Seven283.record)) (u:=Proposals.Seven283.instructions) Proposals.Seven283.checked) (correctAppend (Pack104.singleton (r:=(152,Proposals.Seven152.record)) (u:=Proposals.Seven152.instructions) Proposals.Seven152.checked) (Pack104.singleton (r:=(258,Proposals.Seven258.record)) (u:=Proposals.Seven258.instructions) Proposals.Seven258.checked)))) (correctAppend (correctAppend (Pack104.singleton (r:=(361,Proposals.Seven361.record)) (u:=Proposals.Seven361.instructions) Proposals.Seven361.checked) (Pack104.singleton (r:=(485,Proposals.Seven485.record)) (u:=Proposals.Seven485.instructions) Proposals.Seven485.checked)) (correctAppend (Pack104.singleton (r:=(736,Proposals.Seven736.record)) (u:=Proposals.Seven736.instructions) Proposals.Seven736.checked) (correctAppend (Pack104.singleton (r:=(703,Proposals.Seven703.record)) (u:=Proposals.Seven703.instructions) Proposals.Seven703.checked) (Pack104.singleton (r:=(163,Proposals.Seven163.record)) (u:=Proposals.Seven163.instructions) Proposals.Seven163.checked))))),
   fromCensus (by decide +kernel)⟩

#print axioms verified
end Close105.PartSeven03
