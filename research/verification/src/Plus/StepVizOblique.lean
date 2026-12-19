import Plus.StepVizMatrix
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

set_option maxHeartbeats 24000000
set_option maxRecDepth 24576
namespace Cert
theorem cross : ∀ a b, timesZ faces (X a) (Y b)=0 := by
  apply bothI vxAll vyAll
  decide +kernel

theorem width : ∀ i b, timesZ faces (Y b) (col i)=0 := by
  apply bothI allFaces vyAll
  decide +kernel

theorem height : ∀ i a, timesZ faces (X a) (oth i)=0 := by
  apply bothI allFaces vxAll
  decide +kernel
end Cert
end Frame09
