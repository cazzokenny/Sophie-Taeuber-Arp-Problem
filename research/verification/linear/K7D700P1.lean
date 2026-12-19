import K7D700Root

open Linear78 Batch79
namespace Cases79.K7D700P1
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K7D700Root
def tests : List Proof := [
 [(1,.cut 5 ⟨1,1,1,0,0,0⟩ 925820 1000000),
  (1,.cut 6 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (71429,.width 2 1),
  (6,.equation 0 5 false),
  (1000000,.equation 2 9 false),
  (1000000,.equation 6 13 true)],
 [(1,.cut 5 ⟨1,1,1,0,0,0⟩ 925820 1000000),
  (1,.cut 6 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (71429,.width 1 1),
  (1000000,.equation 2 9 false),
  (6,.equation 3 8 false),
  (1000006,.equation 6 13 true)]]

theorem batch : checked layout 1 2 tests=true := by decide +kernel
#print axioms batch
end Cases79.K7D700P1
