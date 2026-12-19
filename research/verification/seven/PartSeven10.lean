import ReadPacked
import Cluster1092
import Cluster265
import Cluster227
import Cluster893
import Cluster296
import Cluster1241
import Cluster175
import Cluster256
import Cluster231
import Cluster897
open Sparse97 Pack104
namespace Close105.PartSeven10
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def records : Actual := ((([raw (1092,Proposals.Seven1092.record)] ++ [raw (265,Proposals.Seven265.record)]) ++ ([raw (227,Proposals.Seven227.record)] ++ ([raw (893,Proposals.Seven893.record)] ++ [raw (296,Proposals.Seven296.record)]))) ++ (([raw (1241,Proposals.Seven1241.record)] ++ [raw (175,Proposals.Seven175.record)]) ++ ([raw (256,Proposals.Seven256.record)] ++ ([raw (231,Proposals.Seven231.record)] ++ [raw (897,Proposals.Seven897.record)]))))

def mask : Nat := 0x20000000000000000000000000000000000001000000000000000000000000000000000000000000000000220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000002010000008800000000000080000000000000000000000000000000000000000000

theorem verified : Certified records 10 mask :=
  ⟨(correctAppend (correctAppend (correctAppend (saved (r:=(1092,Proposals.Seven1092.record)) (a:=Proposals.Seven1092.instructions) Proposals.Seven1092.checked) (saved (r:=(265,Proposals.Seven265.record)) (a:=Proposals.Seven265.instructions) Proposals.Seven265.checked)) (correctAppend (saved (r:=(227,Proposals.Seven227.record)) (a:=Proposals.Seven227.instructions) Proposals.Seven227.checked) (correctAppend (saved (r:=(893,Proposals.Seven893.record)) (a:=Proposals.Seven893.instructions) Proposals.Seven893.checked) (saved (r:=(296,Proposals.Seven296.record)) (a:=Proposals.Seven296.instructions) Proposals.Seven296.checked)))) (correctAppend (correctAppend (saved (r:=(1241,Proposals.Seven1241.record)) (a:=Proposals.Seven1241.instructions) Proposals.Seven1241.checked) (saved (r:=(175,Proposals.Seven175.record)) (a:=Proposals.Seven175.instructions) Proposals.Seven175.checked)) (correctAppend (saved (r:=(256,Proposals.Seven256.record)) (a:=Proposals.Seven256.instructions) Proposals.Seven256.checked) (correctAppend (saved (r:=(231,Proposals.Seven231.record)) (a:=Proposals.Seven231.instructions) Proposals.Seven231.checked) (saved (r:=(897,Proposals.Seven897.record)) (a:=Proposals.Seven897.instructions) Proposals.Seven897.checked))))),
   fromCensus (by decide +kernel)⟩

#print axioms verified
end Close105.PartSeven10
