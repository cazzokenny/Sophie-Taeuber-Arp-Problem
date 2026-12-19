import ReadPacked
import Pilot1021
import Pilot293
import Pilot229
import Pilot215
import Pilot142
import Pilot242
import Pilot1244
import Pilot239
import Pilot1101
import Pilot205
open Sparse97 Pack104
namespace Close105.PartSeven06
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def records : Actual := ((([raw (1021,Proposals.Seven1021.record)] ++ [raw (293,Proposals.Seven293.record)]) ++ ([raw (229,Proposals.Seven229.record)] ++ ([raw (215,Proposals.Seven215.record)] ++ [raw (142,Proposals.Seven142.record)]))) ++ (([raw (242,Proposals.Seven242.record)] ++ [raw (1244,Proposals.Seven1244.record)]) ++ ([raw (239,Proposals.Seven239.record)] ++ ([raw (1101,Proposals.Seven1101.record)] ++ [raw (205,Proposals.Seven205.record)]))))

def mask : Nat := 0x100000000000000000000000000000000000200000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000004802000802000000000000000400000000000000000000000000000000000

theorem verified : Certified records 10 mask :=
  ⟨(correctAppend (correctAppend (correctAppend (Pack104.singleton (r:=(1021,Proposals.Seven1021.record)) (u:=Proposals.Seven1021.instructions) Proposals.Seven1021.checked) (Pack104.singleton (r:=(293,Proposals.Seven293.record)) (u:=Proposals.Seven293.instructions) Proposals.Seven293.checked)) (correctAppend (Pack104.singleton (r:=(229,Proposals.Seven229.record)) (u:=Proposals.Seven229.instructions) Proposals.Seven229.checked) (correctAppend (Pack104.singleton (r:=(215,Proposals.Seven215.record)) (u:=Proposals.Seven215.instructions) Proposals.Seven215.checked) (Pack104.singleton (r:=(142,Proposals.Seven142.record)) (u:=Proposals.Seven142.instructions) Proposals.Seven142.checked)))) (correctAppend (correctAppend (saved (r:=(242,Proposals.Seven242.record)) (a:=Proposals.Seven242.instructions) Proposals.Seven242.checked) (Pack104.singleton (r:=(1244,Proposals.Seven1244.record)) (u:=Proposals.Seven1244.instructions) Proposals.Seven1244.checked)) (correctAppend (saved (r:=(239,Proposals.Seven239.record)) (a:=Proposals.Seven239.instructions) Proposals.Seven239.checked) (correctAppend (saved (r:=(1101,Proposals.Seven1101.record)) (a:=Proposals.Seven1101.instructions) Proposals.Seven1101.checked) (saved (r:=(205,Proposals.Seven205.record)) (a:=Proposals.Seven205.instructions) Proposals.Seven205.checked))))),
   fromCensus (by decide +kernel)⟩

#print axioms verified
end Close105.PartSeven06
