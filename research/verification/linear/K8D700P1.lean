import K8D700Root

open Linear78 Batch79
namespace Cases79.K8D700P1
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K8D700Root
def tests : List Proof := [
 [(1,.cut 6 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (1000000,.rim 4),
  (62500,.width 3 2)]]

theorem batch : checked layout 1 1 tests=true := by decide +kernel
#print axioms batch
end Cases79.K8D700P1
