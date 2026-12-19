import Plus.StepVizMatrix
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

set_option maxHeartbeats 24000000
set_option maxRecDepth 24576
namespace Cert
theorem complement : ∀ i j,cmp i j=twice i j := by
  apply bothI allFaces allFaces
  decide +kernel
end Cert
end Frame09
