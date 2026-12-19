import K8D703Root

open Linear78 Batch79
namespace Cases79.K8D703P0
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K8D703Root
def tests : List Proof := [
 ]

theorem batch : checked layout 0 0 tests=true := by decide +kernel
#print axioms batch
end Cases79.K8D703P0
