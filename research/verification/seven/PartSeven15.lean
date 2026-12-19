import ReadPacked
import Cluster331
import Cluster329
import Cluster298
import Cluster351
import Cluster333
import Cluster349
import Cluster233
import Cluster894
import Cluster1022
import Cluster244
open Sparse97 Pack104
namespace Close105.PartSeven15
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def records : Actual := ((([raw (331,Proposals.Seven331.record)] ++ [raw (329,Proposals.Seven329.record)]) ++ ([raw (298,Proposals.Seven298.record)] ++ ([raw (351,Proposals.Seven351.record)] ++ [raw (333,Proposals.Seven333.record)]))) ++ (([raw (349,Proposals.Seven349.record)] ++ [raw (233,Proposals.Seven233.record)]) ++ ([raw (894,Proposals.Seven894.record)] ++ ([raw (1022,Proposals.Seven1022.record)] ++ [raw (244,Proposals.Seven244.record)]))))

def mask : Nat := 0x400000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0002a0000000400000000000010020000000000000000000000000000000000000000000000000000000000

theorem verified : Certified records 10 mask :=
  ⟨(correctAppend (correctAppend (correctAppend (saved (r:=(331,Proposals.Seven331.record)) (a:=Proposals.Seven331.instructions) Proposals.Seven331.checked) (saved (r:=(329,Proposals.Seven329.record)) (a:=Proposals.Seven329.instructions) Proposals.Seven329.checked)) (correctAppend (saved (r:=(298,Proposals.Seven298.record)) (a:=Proposals.Seven298.instructions) Proposals.Seven298.checked) (correctAppend (saved (r:=(351,Proposals.Seven351.record)) (a:=Proposals.Seven351.instructions) Proposals.Seven351.checked) (saved (r:=(333,Proposals.Seven333.record)) (a:=Proposals.Seven333.instructions) Proposals.Seven333.checked)))) (correctAppend (correctAppend (saved (r:=(349,Proposals.Seven349.record)) (a:=Proposals.Seven349.instructions) Proposals.Seven349.checked) (saved (r:=(233,Proposals.Seven233.record)) (a:=Proposals.Seven233.instructions) Proposals.Seven233.checked)) (correctAppend (saved (r:=(894,Proposals.Seven894.record)) (a:=Proposals.Seven894.instructions) Proposals.Seven894.checked) (correctAppend (saved (r:=(1022,Proposals.Seven1022.record)) (a:=Proposals.Seven1022.instructions) Proposals.Seven1022.checked) (saved (r:=(244,Proposals.Seven244.record)) (a:=Proposals.Seven244.instructions) Proposals.Seven244.checked))))),
   fromCensus (by decide +kernel)⟩

#print axioms verified
end Close105.PartSeven15
