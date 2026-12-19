import Branches

open Linear78 Batch79
namespace Cases79.K8D341
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

def layout : Disk := ⟨8,8,(3,4),[3, 4, 5, 2],[[2, 5, 6, 0], [6, 7, 0], [1, 2, 0]]⟩
def tests : List Proof := [
 [(1,.cut 3 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (62500,.width 7 0),
  (62500,.width 6 0),
  (1000000,.rim 5)],
 [(62500,.width 1 0),
  (1000000,.rim 2),
  (1,.cut 4 ⟨1,1,1,0,0,0⟩ 866025 1000000)]]

theorem batch : (decide ((entire layout).length=2) &&
    accepts 0 layout.r layout.k (entire layout) tests)=true := by decide +kernel
theorem clear : Direct layout := direct batch
#print axioms clear
end Cases79.K8D341
