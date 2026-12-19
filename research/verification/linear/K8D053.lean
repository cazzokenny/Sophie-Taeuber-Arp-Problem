import Branches

open Linear78 Batch79
namespace Cases79.K8D053
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

def layout : Disk := ⟨8,8,(6,3),[6, 3, 4, 5],[[0, 2, 3, 6], [0, 1, 2], [0, 6, 7]]⟩
def tests : List Proof := [
 [(1000000,.rim 3),
  (62500,.width 1 2),
  (62500,.width 2 2),
  (1,.cut 5 ⟨1,1,1,0,0,0⟩ 866025 1000000)],
 [(1,.cut 4 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (1000000,.rim 6),
  (62500,.width 7 0)]]

theorem batch : (decide ((entire layout).length=2) &&
    accepts 0 layout.r layout.k (entire layout) tests)=true := by decide +kernel
theorem clear : Direct layout := direct batch
#print axioms clear
end Cases79.K8D053
