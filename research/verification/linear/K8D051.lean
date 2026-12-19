import Branches

open Linear78 Batch79
namespace Cases79.K8D051
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

def layout : Disk := ⟨8,8,(0,5),[0, 5, 6, 7],[[0, 2, 3, 5], [0, 1, 2], [5, 3, 4]]⟩
def tests : List Proof := [
 [(1000000,.rim 5),
  (1,.cut 7 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (62500,.width 4 2)],
 [(62500,.width 1 0),
  (1,.cut 6 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (1000000,.rim 0)],
 [(1,.cut 7 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (62500,.width 4 0),
  (1000000,.rim 5)],
 [(1,.cut 6 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (1000000,.rim 0),
  (62500,.width 1 1)]]

theorem batch : (decide ((entire layout).length=4) &&
    accepts 0 layout.r layout.k (entire layout) tests)=true := by decide +kernel
theorem clear : Direct layout := direct batch
#print axioms clear
end Cases79.K8D051
