import Branches

open Linear78 Batch79
namespace Cases79.K8D046
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

def layout : Disk := ⟨8,8,(0,1),[0, 1, 2],[[0, 2, 3, 4], [0, 4, 5, 6], [0, 6, 7]]⟩
def tests : List Proof := [
 [(1,.cut 6 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (1000000,.rim 4),
  (1,.cut 2 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (1000000,.equation 0 6 false)]]

theorem batch : (decide ((entire layout).length=1) &&
    accepts 0 layout.r layout.k (entire layout) tests)=true := by decide +kernel
theorem clear : Direct layout := direct batch
#print axioms clear
end Cases79.K8D046
