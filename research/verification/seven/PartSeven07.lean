import ReadPacked
import Pilot439
import Pilot488
import Pilot240
import Pilot174
import Pilot481
import Pilot495
import Pilot735
import Cluster249
import Cluster289
import Cluster483
open Sparse97 Pack104
namespace Close105.PartSeven07
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def records : Actual := ((([raw (439,Proposals.Seven439.record)] ++ [raw (488,Proposals.Seven488.record)]) ++ ([raw (240,Proposals.Seven240.record)] ++ ([raw (174,Proposals.Seven174.record)] ++ [raw (481,Proposals.Seven481.record)]))) ++ (([raw (495,Proposals.Seven495.record)] ++ [raw (735,Proposals.Seven735.record)]) ++ ([raw (249,Proposals.Seven249.record)] ++ ([raw (289,Proposals.Seven289.record)] ++ [raw (483,Proposals.Seven483.record)]))))

def mask : Nat := 0x800000000000000000000000000000000000000000000000000000000000810a000000000080000000000000000000000000000000000002000000000201000000000000000040000000000000000000000000000000000000000000

theorem verified : Certified records 10 mask :=
  ⟨(correctAppend (correctAppend (correctAppend (saved (r:=(439,Proposals.Seven439.record)) (a:=Proposals.Seven439.instructions) Proposals.Seven439.checked) (saved (r:=(488,Proposals.Seven488.record)) (a:=Proposals.Seven488.instructions) Proposals.Seven488.checked)) (correctAppend (saved (r:=(240,Proposals.Seven240.record)) (a:=Proposals.Seven240.instructions) Proposals.Seven240.checked) (correctAppend (saved (r:=(174,Proposals.Seven174.record)) (a:=Proposals.Seven174.instructions) Proposals.Seven174.checked) (saved (r:=(481,Proposals.Seven481.record)) (a:=Proposals.Seven481.instructions) Proposals.Seven481.checked)))) (correctAppend (correctAppend (saved (r:=(495,Proposals.Seven495.record)) (a:=Proposals.Seven495.instructions) Proposals.Seven495.checked) (saved (r:=(735,Proposals.Seven735.record)) (a:=Proposals.Seven735.instructions) Proposals.Seven735.checked)) (correctAppend (saved (r:=(249,Proposals.Seven249.record)) (a:=Proposals.Seven249.instructions) Proposals.Seven249.checked) (correctAppend (saved (r:=(289,Proposals.Seven289.record)) (a:=Proposals.Seven289.instructions) Proposals.Seven289.checked) (saved (r:=(483,Proposals.Seven483.record)) (a:=Proposals.Seven483.instructions) Proposals.Seven483.checked))))),
   fromCensus (by decide +kernel)⟩

#print axioms verified
end Close105.PartSeven07
