import K7D700Root

open Linear78 Batch79
namespace Cases79.K7D700P2
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K7D700Root
def tests : List Proof := [
 [(71429,.width 2 1),
  (1,.cut 4 ⟨1,1,1,0,0,0⟩ 925820 1000000),
  (1,.cut 6 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (6,.equation 0 5 false),
  (1000000,.equation 2 9 false),
  (1000000,.equation 6 13 true)],
 [(71429,.width 1 1),
  (1,.cut 4 ⟨1,1,1,0,0,0⟩ 925820 1000000),
  (1,.cut 6 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (1000000,.equation 2 9 false),
  (6,.equation 3 8 false),
  (1000006,.equation 6 13 true)]]

theorem batch : checked layout 2 2 tests=true := by decide +kernel
#print axioms batch
end Cases79.K7D700P2
