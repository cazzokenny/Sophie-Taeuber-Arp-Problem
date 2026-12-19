import Branches

open Linear78 Batch79
namespace Cases79.K8D340
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

def layout : Disk := ⟨8,8,(2,3),[2, 3, 4, 1],[[1, 4, 0], [4, 5, 6, 0], [6, 7, 0]]⟩
def tests : List Proof := [
 [(1000000,.rim 4),
  (1,.cut 6 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (1,.cut 2 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (1000000,.equation 2 5 false)],
 [(5011853192107557218,.width 7 2),
  (10565519,.cut 6 ⟨7589750,10000000,4285250,1875000,-535250,-2410250⟩ 4897232955966 1000000),
  (9456137949752,.cut 2 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (7926176,.cut 1 ⟨0,-1339750,535250,10000000,10000000,1339750⟩ 4913459443520 1000000),
  (68642662921539,.cut 3 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (8421053,.cut 4 ⟨10000000,535250,2410250,1875000,1339750,10000000⟩ 5661469769690 1000000),
  (19810344881529084512,.equation 2 5 false),
  (64400176698720915488,.equation 6 8 true),
  (9456138618250000000,.equation 7 12 false)]]

theorem batch : (decide ((entire layout).length=2) &&
    accepts 0 layout.r layout.k (entire layout) tests)=true := by decide +kernel
theorem clear : Direct layout := direct batch
#print axioms clear
end Cases79.K8D340
