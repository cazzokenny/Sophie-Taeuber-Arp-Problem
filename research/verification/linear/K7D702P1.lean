import K7D702Root

open Linear78 Batch79
namespace Cases79.K7D702P1
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K7D702Root
def tests : List Proof := [
 [(1,.cut 5 ⟨1,1,1,0,0,0⟩ 925820 1000000),
  (71429,.width 6 0),
  (1,.cut 2 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (1000006,.equation 2 10 false),
  (6,.equation 3 9 true)],
 [(500000,.cut 3 ⟨1,1,1,0,0,0⟩ 925820 1000000),
  (500000,.cut 0 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (500000,.cut 6 ⟨1,1,1,0,0,0⟩ 925820 1000000),
  (1000000,.cut 5 ⟨1,1,1,0,0,0⟩ 925820 1000000),
  (1000000,.cut 2 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (500000000000,.equation 2 10 false),
  (500000000000,.equation 3 9 false),
  (500000000000,.equation 7 13 true)],
 [(1,.cut 5 ⟨1,1,1,0,0,0⟩ 925820 1000000),
  (71429,.width 6 0),
  (1,.cut 2 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (1000006,.equation 2 10 false),
  (6,.equation 3 9 true)],
 [(1,.cut 5 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (71429,.width 3 2),
  (1,.cut 1 ⟨1,1,1,0,0,0⟩ 925820 1000000),
  (1000000,.equation 2 10 true),
  (1000000,.equation 3 9 false),
  (6,.equation 7 13 true)],
 [(71429,.width 5 0),
  (1,.cut 6 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (1,.cut 2 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (1000000,.equation 0 6 true),
  (1000000,.equation 2 10 false)],
 [(71429,.width 5 0),
  (1,.cut 6 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (1,.cut 2 ⟨1,1,0,0,0,1⟩ 925820 1000000),
  (1000000,.equation 0 6 true),
  (1000000,.equation 2 10 false)]]

theorem batch : checked layout 1 6 tests=true := by decide +kernel
#print axioms batch
end Cases79.K7D702P1
