import ReadPacked
import Cluster164
import Cluster292
import Cluster731
import Cluster1097
import Cluster831
import Cluster176
import Cluster228
import Cluster177
import Cluster1239
import Cluster290
open Sparse97 Pack104
namespace Close105.PartSeven08
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def records : Actual := ((([raw (164,Proposals.Seven164.record)] ++ [raw (292,Proposals.Seven292.record)]) ++ ([raw (731,Proposals.Seven731.record)] ++ ([raw (1097,Proposals.Seven1097.record)] ++ [raw (831,Proposals.Seven831.record)]))) ++ (([raw (176,Proposals.Seven176.record)] ++ [raw (228,Proposals.Seven228.record)]) ++ ([raw (177,Proposals.Seven177.record)] ++ ([raw (1239,Proposals.Seven1239.record)] ++ [raw (290,Proposals.Seven290.record)]))))

def mask : Nat := 0x8000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014000000000000001000000000000300100000000000000000000000000000000000000000

theorem verified : Certified records 10 mask :=
  ⟨(correctAppend (correctAppend (correctAppend (saved (r:=(164,Proposals.Seven164.record)) (a:=Proposals.Seven164.instructions) Proposals.Seven164.checked) (saved (r:=(292,Proposals.Seven292.record)) (a:=Proposals.Seven292.instructions) Proposals.Seven292.checked)) (correctAppend (saved (r:=(731,Proposals.Seven731.record)) (a:=Proposals.Seven731.instructions) Proposals.Seven731.checked) (correctAppend (saved (r:=(1097,Proposals.Seven1097.record)) (a:=Proposals.Seven1097.instructions) Proposals.Seven1097.checked) (saved (r:=(831,Proposals.Seven831.record)) (a:=Proposals.Seven831.instructions) Proposals.Seven831.checked)))) (correctAppend (correctAppend (saved (r:=(176,Proposals.Seven176.record)) (a:=Proposals.Seven176.instructions) Proposals.Seven176.checked) (saved (r:=(228,Proposals.Seven228.record)) (a:=Proposals.Seven228.instructions) Proposals.Seven228.checked)) (correctAppend (saved (r:=(177,Proposals.Seven177.record)) (a:=Proposals.Seven177.instructions) Proposals.Seven177.checked) (correctAppend (saved (r:=(1239,Proposals.Seven1239.record)) (a:=Proposals.Seven1239.instructions) Proposals.Seven1239.checked) (saved (r:=(290,Proposals.Seven290.record)) (a:=Proposals.Seven290.instructions) Proposals.Seven290.checked))))),
   fromCensus (by decide +kernel)⟩

#print axioms verified
end Close105.PartSeven08
