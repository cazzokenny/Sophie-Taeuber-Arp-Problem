import ChartProof00
import ChartProof01
import ChartProof02
import ChartProof03
import ChartProof04
import ChartProof05
import ChartProof06
import ChartProof07
import ChartProof08
import TwinsDone
open Chart99 Case101
namespace Local102
set_option maxHeartbeats 120000000

def sample : List Input := [ChartProof00.item,ChartProof01.item,ChartProof02.item,ChartProof03.item,ChartProof04.item,ChartProof05.item,ChartProof06.item,ChartProof07.item,ChartProof08.item]

theorem tested : closed sample := by
  unfold sample
  apply closedCons ChartProof00.verified
  apply closedCons ChartProof01.verified
  apply closedCons ChartProof02.verified
  apply closedCons ChartProof03.verified
  apply closedCons ChartProof04.verified
  apply closedCons ChartProof05.verified
  apply closedCons ChartProof06.verified
  apply closedCons ChartProof07.verified
  apply closedCons ChartProof08.verified
  simp [closed]

def known := sample ++ Batch101.records

theorem total : known.length=35 := by decide +kernel
theorem distinct : (known.map Input.X).Nodup := by decide +kernel

theorem proved : closed known := by
  intro a h
  rcases List.mem_append.mp h with b|b
  · exact tested _ b
  exact Batch101.all _ b

#print axioms proved
#print axioms distinct
end Local102
