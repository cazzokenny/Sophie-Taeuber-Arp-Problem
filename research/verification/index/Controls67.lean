import Plus.More67One
import Plus.More67Coverage
namespace Controls67
open More67 Count15 Narrow
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

theorem rational :
    Yeq 9 2 1 1 1 3 ∧ Beq 3 2 1 1 1 3 ∧
    ¬ Yeq 8 2 1 1 1 3 ∧ ¬ Beq 4 2 1 1 1 3 := by unfold Yeq Beq;decide +kernel

theorem wrongInverse :
    point true 254744 1 [(13,11),(5,1)] = true ∧
    point true 254744 1 [(13,10),(5,1)] = false ∧
    point true 254744 1 [(13,11)] = false ∧
    block true 254744 254741 0 2 [[(13,11),(5,1)]] = false := by decide +kernel

def entry : Lot := ⟨192,32137,127207,16,1,[127363]⟩
theorem endpoints :
    approved 127370 1 127207 2000000 [entry]=true ∧
    approved 127370 1 127207 2000000 [entry,entry]=false ∧
    score 192 32137 [entry]=16 ∧ score 191 32137 [entry]=0 ∧
    score 192 32138 [entry]=0 ∧ passes 127370 [] 192 []=false := by decide +kernel

theorem denominators :
    rejects 1 1 1 1 1=true ∧ rejects 2 1 1 1 1=false ∧
    rejects 1 1 1 1 0=false ∧ many 1 1 1 [1,2] [1]=false ∧
    completeData 254744 64892467599 [] [(254741,1),(84913,1),(3,2),(2,3)] [1]=true ∧
    completeData 254744 64892467599 [] [(254741,1),(84913,1),(3,2),(2,3)] []=false ∧
    completeData 254744 64892467599 [] [(254741,1),(84913,1),(3,1),(2,3)] [1]=false := by
  decide +kernel

theorem distinctions :
    shapes []=0 ∧ shapes [.box 4,.trap 4,.box 4]=2 ∧
    shapes [.trap 1,.trap 1,.trap 1]=1 ∧ shapes [.trap 1,.trap 2,.box 1]=3 := by decide +kernel
-- Both orientations of the only row returned by the two independent scans.
-- This is a check of the row itself. It does not claim completeness of either scan.
theorem powerParity (g h : Nat) :
    96*(g*523874329906)≠96*(h*523874276890)+119989756886297*(466*10*24) ∧
    96*(g*523874276890)≠96*(h*523874329906)+119989756886297*(10*466*24) := by
  constructor <;> omega

#print axioms rational
#print axioms wrongInverse
#print axioms endpoints
#print axioms denominators
#print axioms distinctions
#print axioms powerParity
end Controls67
