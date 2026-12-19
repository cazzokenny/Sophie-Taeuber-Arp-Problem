import K7D037Root

open Linear78 Batch79
namespace Cases79.K7D037P2
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K7D037Root
def tests : List Proof := [
 ]

theorem batch : checked layout 2 0 tests=true := by decide +kernel
#print axioms batch
end Cases79.K7D037P2
