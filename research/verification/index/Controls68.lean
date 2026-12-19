import Plus.Step68Sharp
import Plus.Step68ChainRank
import Plus.Step68Core
import Plus.Step68Orbit
namespace Controls68
open Grid68 Chain68 Core68 Trace68
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def half : Nat := radix+2*radix^3
def bothHalves : Nat := half+(half+radix+1)*radix^4
theorem splitSquare :
    test ⟨2,1,false,bothHalves⟩=true ∧
    test ⟨2,1,true,bothHalves⟩=false ∧ test ⟨2,2,false,bothHalves⟩=false ∧
    test ⟨2,1,false,bothHalves+1⟩=false ∧ test ⟨2,1,false,half+half*radix^4⟩=false :=
  by decide +kernel
theorem cutoff :
    admissible ⟨20,10,true,0⟩=true ∧ admissible ⟨20,11,true,0⟩=false ∧
    admissible ⟨22,18,true,0⟩=true ∧ admissible ⟨22,19,true,0⟩=false ∧
    admissible ⟨19,10,true,0⟩=false ∧ admissible ⟨23,23,false,0⟩=false :=
  by decide +kernel
theorem triples :
    (0,0,0)∉codes 4 false ∧ (1,1,2)∈codes 4 false ∧ (1,1,2)∉codes 4 true ∧
    (0,0,3)∈codes 4 true ∧ (2,1,3)∉codes 4 false ∧ (0,0,4)∉codes 4 true :=
  by decide +kernel
theorem steps :
    ¬ corner W (25/26) w h ∧ ¬ corner W (25/26) h w ∧
    share w (25/26) ∧ ¬ share (75/79) (24/25) := by decide +kernel
theorem recurrence :
    Trace68.trace 3 5 2=(-41) ∧ Trace68.trace 3 5 3=(-198) ∧
    Trace68.trace 3 5 4=431 ∧ Trace68.trace 3 5 5=6243 := by decide +kernel
#print axioms splitSquare
#print axioms cutoff
#print axioms triples
#print axioms steps
#print axioms recurrence
end Controls68
