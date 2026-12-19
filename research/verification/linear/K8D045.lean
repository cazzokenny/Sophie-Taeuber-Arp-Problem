import Branches

open Linear78 Batch79
namespace Cases79.K8D045
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

def layout : Disk := ⟨8,8,(0,5),[0, 5, 6, 7],[[0, 4, 5], [0, 2, 3, 4], [0, 1, 2]]⟩
def tests : List Proof := [
 [(1,.cut 2 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (1,.cut 7 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (62500,.width 4 1),
  (62500,.width 5 1),
  (1000000,.equation 2 3 true)],
 [(18750000000000,.cut 7 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (86602500000000,.cut 2 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (81250000000000,.cut 6 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (10000000,.cut 4 ⟨10000000,535250,-1339750,0,1339750,10000000⟩ 4913459443520 1000000),
  (100000000000000000000,.length 9 10),
  (86602500000000000000,.equation 2 3 true),
  (18750000000000000000,.equation 6 7 true),
  (81250000000000000000,.equation 9 10 false)],
 [(1,.cut 6 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (1000000,.rim 0),
  (62500,.width 1 1)]]

theorem batch : (decide ((entire layout).length=3) &&
    accepts 0 layout.r layout.k (entire layout) tests)=true := by decide +kernel
theorem clear : Direct layout := direct batch
#print axioms clear
end Cases79.K8D045
