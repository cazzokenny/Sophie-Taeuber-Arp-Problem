import K8D701Root

open Linear78 Batch79
namespace Cases79.K8D701P2
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K8D701Root
def tests : List Proof := [
 [(62500,.width 6 0),
  (1,.cut 3 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (1000000,.rim 5)]]

theorem batch : checked layout 2 1 tests=true := by decide +kernel
#print axioms batch
end Cases79.K8D701P2
