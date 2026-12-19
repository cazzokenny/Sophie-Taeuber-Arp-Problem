import Branches

open Linear78 Batch79
namespace Cases79.K8D337
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

def layout : Disk := ⟨8,8,(1,2),[1, 2, 3, 0],[[3, 4, 0], [4, 5, 6, 0], [6, 7, 0]]⟩
def tests : List Proof := [
 [(1,.cut 6 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (1,.cut 1 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (62500,.width 4 1),
  (62500,.width 3 1),
  (1000000,.equation 2 5 false)],
 [(17797394461451,.cut 1 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (100000000000000000000,.length 9 12),
  (9491944,.cut 4 ⟨10000000,10000000,535250,535250,0,1339750⟩ 5174823905518 1000000),
  (82202605538549,.cut 2 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (94919437127738,.cut 6 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (94919437127738000000,.equation 2 5 false),
  (17797392127738000000,.equation 6 8 false),
  (17797391974000000000,.equation 9 12 false)],
 [(62500,.width 7 0),
  (1000000,.rim 0),
  (1,.cut 2 ⟨1,1,1,0,0,0⟩ 866025 1000000)]]

theorem batch : (decide ((entire layout).length=3) &&
    accepts 0 layout.r layout.k (entire layout) tests)=true := by decide +kernel
theorem clear : Direct layout := direct batch
#print axioms clear
end Cases79.K8D337
