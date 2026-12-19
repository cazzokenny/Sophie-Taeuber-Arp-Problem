import K7D701Root

open Linear78 Batch79
namespace Cases79.K7D701P6
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K7D701Root
def tests : List Proof := [
 [(71429,.width 0 1),
  (1,.cut 3 ⟨1,1,1,0,0,0⟩ 925820 1000000),
  (1,.cut 6 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (1000000,.equation 2 10 false),
  (6,.equation 3 9 false),
  (1000006,.equation 6 13 true)]]

theorem batch : checked layout 6 1 tests=true := by decide +kernel
#print axioms batch
end Cases79.K7D701P6
