import ReadPacked
import Cluster1089
import Cluster965
import Cluster482
import Cluster255
import Cluster916
import Cluster1250
import Cluster968
import Cluster796
import Cluster1248
import Cluster226
open Sparse97 Pack104
namespace Close105.PartSeven11
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def records : Actual := ((([raw (1089,Proposals.Seven1089.record)] ++ [raw (965,Proposals.Seven965.record)]) ++ ([raw (482,Proposals.Seven482.record)] ++ ([raw (255,Proposals.Seven255.record)] ++ [raw (916,Proposals.Seven916.record)]))) ++ (([raw (1250,Proposals.Seven1250.record)] ++ [raw (968,Proposals.Seven968.record)]) ++ ([raw (796,Proposals.Seven796.record)] ++ ([raw (1248,Proposals.Seven1248.record)] ++ [raw (226,Proposals.Seven226.record)]))))

def mask : Nat := 0x5000000000000000000000000000000000000000200000000000000000000000000000120000000000010000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000008000000400000000000000000000000000000000000000000000000000000000

theorem verified : Certified records 10 mask :=
  ⟨(correctAppend (correctAppend (correctAppend (saved (r:=(1089,Proposals.Seven1089.record)) (a:=Proposals.Seven1089.instructions) Proposals.Seven1089.checked) (saved (r:=(965,Proposals.Seven965.record)) (a:=Proposals.Seven965.instructions) Proposals.Seven965.checked)) (correctAppend (saved (r:=(482,Proposals.Seven482.record)) (a:=Proposals.Seven482.instructions) Proposals.Seven482.checked) (correctAppend (saved (r:=(255,Proposals.Seven255.record)) (a:=Proposals.Seven255.instructions) Proposals.Seven255.checked) (saved (r:=(916,Proposals.Seven916.record)) (a:=Proposals.Seven916.instructions) Proposals.Seven916.checked)))) (correctAppend (correctAppend (saved (r:=(1250,Proposals.Seven1250.record)) (a:=Proposals.Seven1250.instructions) Proposals.Seven1250.checked) (saved (r:=(968,Proposals.Seven968.record)) (a:=Proposals.Seven968.instructions) Proposals.Seven968.checked)) (correctAppend (saved (r:=(796,Proposals.Seven796.record)) (a:=Proposals.Seven796.instructions) Proposals.Seven796.checked) (correctAppend (saved (r:=(1248,Proposals.Seven1248.record)) (a:=Proposals.Seven1248.instructions) Proposals.Seven1248.checked) (saved (r:=(226,Proposals.Seven226.record)) (a:=Proposals.Seven226.instructions) Proposals.Seven226.checked))))),
   fromCensus (by decide +kernel)⟩

#print axioms verified
end Close105.PartSeven11
