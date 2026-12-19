import ReadPacked
import Pilot473
import Pilot497
import Pilot444
import Pilot153
import Pilot1107
import Pilot505
import Pilot151
import Pilot706
import Pilot147
import Pilot440
open Sparse97 Pack104
namespace Close105.PartSeven01
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def records : Actual := ((([raw (473,Proposals.Seven473.record)] ++ [raw (497,Proposals.Seven497.record)]) ++ ([raw (444,Proposals.Seven444.record)] ++ ([raw (153,Proposals.Seven153.record)] ++ [raw (1107,Proposals.Seven1107.record)]))) ++ (([raw (505,Proposals.Seven505.record)] ++ [raw (151,Proposals.Seven151.record)]) ++ ([raw (706,Proposals.Seven706.record)] ++ ([raw (147,Proposals.Seven147.record)] ++ [raw (440,Proposals.Seven440.record)]))))

def mask : Nat := 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000002020000020000001100000000000000000000000000000000000000000000000000000000000000000000000288000000000000000000000000000000000000

theorem verified : Certified records 10 mask :=
  ⟨(correctAppend (correctAppend (correctAppend (Pack104.singleton (r:=(473,Proposals.Seven473.record)) (u:=Proposals.Seven473.instructions) Proposals.Seven473.checked) (Pack104.singleton (r:=(497,Proposals.Seven497.record)) (u:=Proposals.Seven497.instructions) Proposals.Seven497.checked)) (correctAppend (Pack104.singleton (r:=(444,Proposals.Seven444.record)) (u:=Proposals.Seven444.instructions) Proposals.Seven444.checked) (correctAppend (Pack104.singleton (r:=(153,Proposals.Seven153.record)) (u:=Proposals.Seven153.instructions) Proposals.Seven153.checked) (Pack104.singleton (r:=(1107,Proposals.Seven1107.record)) (u:=Proposals.Seven1107.instructions) Proposals.Seven1107.checked)))) (correctAppend (correctAppend (Pack104.singleton (r:=(505,Proposals.Seven505.record)) (u:=Proposals.Seven505.instructions) Proposals.Seven505.checked) (Pack104.singleton (r:=(151,Proposals.Seven151.record)) (u:=Proposals.Seven151.instructions) Proposals.Seven151.checked)) (correctAppend (Pack104.singleton (r:=(706,Proposals.Seven706.record)) (u:=Proposals.Seven706.instructions) Proposals.Seven706.checked) (correctAppend (Pack104.singleton (r:=(147,Proposals.Seven147.record)) (u:=Proposals.Seven147.instructions) Proposals.Seven147.checked) (Pack104.singleton (r:=(440,Proposals.Seven440.record)) (u:=Proposals.Seven440.instructions) Proposals.Seven440.checked))))),
   fromCensus (by decide +kernel)⟩

#print axioms verified
end Close105.PartSeven01
