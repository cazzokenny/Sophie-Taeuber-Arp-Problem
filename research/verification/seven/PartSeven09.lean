import ReadPacked
import Cluster476
import Cluster246
import Cluster146
import Cluster987
import Cluster917
import Cluster889
import Cluster477
import Cluster921
import Cluster334
import Cluster503
open Sparse97 Pack104
namespace Close105.PartSeven09
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def records : Actual := ((([raw (476,Proposals.Seven476.record)] ++ [raw (246,Proposals.Seven246.record)]) ++ ([raw (146,Proposals.Seven146.record)] ++ ([raw (987,Proposals.Seven987.record)] ++ [raw (917,Proposals.Seven917.record)]))) ++ (([raw (889,Proposals.Seven889.record)] ++ [raw (477,Proposals.Seven477.record)]) ++ ([raw (921,Proposals.Seven921.record)] ++ ([raw (334,Proposals.Seven334.record)] ++ [raw (503,Proposals.Seven503.record)]))))

def mask : Nat := 0x8000000000000000220000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000300000000000000000000000000000000000400000000000000000000040000000000000000000000004000000000000000000000000000000000000

theorem verified : Certified records 10 mask :=
  ⟨(correctAppend (correctAppend (correctAppend (saved (r:=(476,Proposals.Seven476.record)) (a:=Proposals.Seven476.instructions) Proposals.Seven476.checked) (saved (r:=(246,Proposals.Seven246.record)) (a:=Proposals.Seven246.instructions) Proposals.Seven246.checked)) (correctAppend (saved (r:=(146,Proposals.Seven146.record)) (a:=Proposals.Seven146.instructions) Proposals.Seven146.checked) (correctAppend (saved (r:=(987,Proposals.Seven987.record)) (a:=Proposals.Seven987.instructions) Proposals.Seven987.checked) (saved (r:=(917,Proposals.Seven917.record)) (a:=Proposals.Seven917.instructions) Proposals.Seven917.checked)))) (correctAppend (correctAppend (saved (r:=(889,Proposals.Seven889.record)) (a:=Proposals.Seven889.instructions) Proposals.Seven889.checked) (saved (r:=(477,Proposals.Seven477.record)) (a:=Proposals.Seven477.instructions) Proposals.Seven477.checked)) (correctAppend (saved (r:=(921,Proposals.Seven921.record)) (a:=Proposals.Seven921.instructions) Proposals.Seven921.checked) (correctAppend (saved (r:=(334,Proposals.Seven334.record)) (a:=Proposals.Seven334.instructions) Proposals.Seven334.checked) (saved (r:=(503,Proposals.Seven503.record)) (a:=Proposals.Seven503.instructions) Proposals.Seven503.checked))))),
   fromCensus (by decide +kernel)⟩

#print axioms verified
end Close105.PartSeven09
