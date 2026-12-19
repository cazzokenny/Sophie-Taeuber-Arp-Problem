import ReadPacked
import Cluster234
import Cluster307
import Cluster1090
import Cluster301
import Cluster896
import Cluster816
import Cluster247
import Cluster306
import Cluster991
import Cluster967
open Sparse97 Pack104
namespace Close105.PartSeven12
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def records : Actual := ((([raw (234,Proposals.Seven234.record)] ++ [raw (307,Proposals.Seven307.record)]) ++ ([raw (1090,Proposals.Seven1090.record)] ++ ([raw (301,Proposals.Seven301.record)] ++ [raw (896,Proposals.Seven896.record)]))) ++ (([raw (816,Proposals.Seven816.record)] ++ [raw (247,Proposals.Seven247.record)]) ++ ([raw (306,Proposals.Seven306.record)] ++ ([raw (991,Proposals.Seven991.record)] ++ [raw (967,Proposals.Seven967.record)]))))

def mask : Nat := 0x4000000000000000000000000800000800000000000000001000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2000000000000080040000000000000000000000000000000000000000000000000000000000

theorem verified : Certified records 10 mask :=
  ⟨(correctAppend (correctAppend (correctAppend (saved (r:=(234,Proposals.Seven234.record)) (a:=Proposals.Seven234.instructions) Proposals.Seven234.checked) (saved (r:=(307,Proposals.Seven307.record)) (a:=Proposals.Seven307.instructions) Proposals.Seven307.checked)) (correctAppend (saved (r:=(1090,Proposals.Seven1090.record)) (a:=Proposals.Seven1090.instructions) Proposals.Seven1090.checked) (correctAppend (saved (r:=(301,Proposals.Seven301.record)) (a:=Proposals.Seven301.instructions) Proposals.Seven301.checked) (saved (r:=(896,Proposals.Seven896.record)) (a:=Proposals.Seven896.instructions) Proposals.Seven896.checked)))) (correctAppend (correctAppend (saved (r:=(816,Proposals.Seven816.record)) (a:=Proposals.Seven816.instructions) Proposals.Seven816.checked) (saved (r:=(247,Proposals.Seven247.record)) (a:=Proposals.Seven247.instructions) Proposals.Seven247.checked)) (correctAppend (saved (r:=(306,Proposals.Seven306.record)) (a:=Proposals.Seven306.instructions) Proposals.Seven306.checked) (correctAppend (saved (r:=(991,Proposals.Seven991.record)) (a:=Proposals.Seven991.instructions) Proposals.Seven991.checked) (saved (r:=(967,Proposals.Seven967.record)) (a:=Proposals.Seven967.instructions) Proposals.Seven967.checked))))),
   fromCensus (by decide +kernel)⟩

#print axioms verified
end Close105.PartSeven12
