import K8D700Root

open Linear78 Batch79
namespace Cases79.K8D700P2
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

open Cases79.K8D700Root
def tests : List Proof := [
 [(20837545687845,.cut 6 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (15553309,.cut 2 ⟨2679500,-7320500,-6250000,3750000,10000000,10000000⟩ 3882291526920 1000000),
  (79162454312155,.cut 7 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (20837545687845,.cut 1 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (79162454312155,.cut 5 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (20837545562155000000,.equation 0 6 true),
  (79162454312155000000,.equation 3 10 false),
  (20837545777655000000,.equation 4 9 true),
  (100000000000000000000,.equation 7 14 true)]]

theorem batch : checked layout 2 1 tests=true := by decide +kernel
#print axioms batch
end Cases79.K8D700P2
