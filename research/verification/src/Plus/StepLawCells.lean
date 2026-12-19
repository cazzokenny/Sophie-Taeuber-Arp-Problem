import Plus.StepLawCards
open Gaps05
namespace Local05
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

def count (r : Nat) (i j : Int) := (winners r i j).length
theorem localTable :
    (residues.map fun r => casesIJ.map fun ij => count r ij.1 ij.2) =
      [[32,16,16,16],[8,8,16,4],[4,8,8,8],[4,4,8,8],[8,8,4,4],
       [8,4,4,4],[4,4,8,8],[16,8,8,8]] := by decide +kernel
end Local05
