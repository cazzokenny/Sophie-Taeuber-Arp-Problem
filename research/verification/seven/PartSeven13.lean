import ReadPacked
import Cluster241
import Cluster270
import Cluster1096
import Cluster1240
import Cluster336
import Cluster305
import Cluster966
import Cluster817
import Cluster1091
import Cluster892
open Sparse97 Pack104
namespace Close105.PartSeven13
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def records : Actual := ((([raw (241,Proposals.Seven241.record)] ++ [raw (270,Proposals.Seven270.record)]) ++ ([raw (1096,Proposals.Seven1096.record)] ++ ([raw (1240,Proposals.Seven1240.record)] ++ [raw (336,Proposals.Seven336.record)]))) ++ (([raw (305,Proposals.Seven305.record)] ++ [raw (966,Proposals.Seven966.record)]) ++ ([raw (817,Proposals.Seven817.record)] ++ ([raw (1091,Proposals.Seven1091.record)] ++ [raw (892,Proposals.Seven892.record)]))))

def mask : Nat := 0x10000000000000000000000000000000000010800000000000000000000000000000040000000000000000010000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000020000000040000002000000000000000000000000000000000000000000000000000000000000

theorem verified : Certified records 10 mask :=
  ⟨(correctAppend (correctAppend (correctAppend (saved (r:=(241,Proposals.Seven241.record)) (a:=Proposals.Seven241.instructions) Proposals.Seven241.checked) (saved (r:=(270,Proposals.Seven270.record)) (a:=Proposals.Seven270.instructions) Proposals.Seven270.checked)) (correctAppend (saved (r:=(1096,Proposals.Seven1096.record)) (a:=Proposals.Seven1096.instructions) Proposals.Seven1096.checked) (correctAppend (saved (r:=(1240,Proposals.Seven1240.record)) (a:=Proposals.Seven1240.instructions) Proposals.Seven1240.checked) (saved (r:=(336,Proposals.Seven336.record)) (a:=Proposals.Seven336.instructions) Proposals.Seven336.checked)))) (correctAppend (correctAppend (saved (r:=(305,Proposals.Seven305.record)) (a:=Proposals.Seven305.instructions) Proposals.Seven305.checked) (saved (r:=(966,Proposals.Seven966.record)) (a:=Proposals.Seven966.instructions) Proposals.Seven966.checked)) (correctAppend (saved (r:=(817,Proposals.Seven817.record)) (a:=Proposals.Seven817.instructions) Proposals.Seven817.checked) (correctAppend (saved (r:=(1091,Proposals.Seven1091.record)) (a:=Proposals.Seven1091.instructions) Proposals.Seven1091.checked) (saved (r:=(892,Proposals.Seven892.record)) (a:=Proposals.Seven892.instructions) Proposals.Seven892.checked))))),
   fromCensus (by decide +kernel)⟩

#print axioms verified
end Close105.PartSeven13
