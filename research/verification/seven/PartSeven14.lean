import ReadPacked
import Cluster1242
import Cluster353
import Cluster281
import Cluster245
import Cluster299
import Cluster230
import Cluster920
import Cluster271
import Cluster1238
import Cluster1237
open Sparse97 Pack104
namespace Close105.PartSeven14
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def records : Actual := ((([raw (1242,Proposals.Seven1242.record)] ++ [raw (353,Proposals.Seven353.record)]) ++ ([raw (281,Proposals.Seven281.record)] ++ ([raw (245,Proposals.Seven245.record)] ++ [raw (299,Proposals.Seven299.record)]))) ++ (([raw (230,Proposals.Seven230.record)] ++ [raw (920,Proposals.Seven920.record)]) ++ ([raw (271,Proposals.Seven271.record)] ++ ([raw (1238,Proposals.Seven1238.record)] ++ [raw (1237,Proposals.Seven1237.record)]))))

def mask : Nat := 0x46000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000800020080000020004000000000000000000000000000000000000000000000000000000000

theorem verified : Certified records 10 mask :=
  ⟨(correctAppend (correctAppend (correctAppend (saved (r:=(1242,Proposals.Seven1242.record)) (a:=Proposals.Seven1242.instructions) Proposals.Seven1242.checked) (saved (r:=(353,Proposals.Seven353.record)) (a:=Proposals.Seven353.instructions) Proposals.Seven353.checked)) (correctAppend (saved (r:=(281,Proposals.Seven281.record)) (a:=Proposals.Seven281.instructions) Proposals.Seven281.checked) (correctAppend (saved (r:=(245,Proposals.Seven245.record)) (a:=Proposals.Seven245.instructions) Proposals.Seven245.checked) (saved (r:=(299,Proposals.Seven299.record)) (a:=Proposals.Seven299.instructions) Proposals.Seven299.checked)))) (correctAppend (correctAppend (saved (r:=(230,Proposals.Seven230.record)) (a:=Proposals.Seven230.instructions) Proposals.Seven230.checked) (saved (r:=(920,Proposals.Seven920.record)) (a:=Proposals.Seven920.instructions) Proposals.Seven920.checked)) (correctAppend (saved (r:=(271,Proposals.Seven271.record)) (a:=Proposals.Seven271.instructions) Proposals.Seven271.checked) (correctAppend (saved (r:=(1238,Proposals.Seven1238.record)) (a:=Proposals.Seven1238.instructions) Proposals.Seven1238.checked) (saved (r:=(1237,Proposals.Seven1237.record)) (a:=Proposals.Seven1237.instructions) Proposals.Seven1237.checked))))),
   fromCensus (by decide +kernel)⟩

#print axioms verified
end Close105.PartSeven14
