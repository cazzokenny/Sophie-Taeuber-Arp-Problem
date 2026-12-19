import Branches

open Linear78 Batch79
namespace Cases79.K8D338
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

def layout : Disk := ⟨8,8,(6,7),[6, 7, 0],[[4, 5, 6, 0], [1, 3, 4, 0], [2, 3, 1]]⟩
def tests : List Proof := [
 [(62500,.width 2 0),
  (1000000,.length 1 3),
  (1000000,.rim 4),
  (1,.cut 6 ⟨1,1,1,0,0,0⟩ 866025 1000000)],
 [(48810972128826,.cut 3 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (11547011,.cut 6 ⟨8125000,4910250,-1339750,-6250000,3750000,10000000⟩ 4660497224009 1000000),
  (6706796,.cut 4 ⟨6250000,4910250,535250,10000000,10000000,1339750⟩ 6459118260500 1000000),
  (47599215493783,.cut 1 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (9047008,.cut 7 ⟨10000000,6785250,-3214750,-8125000,1875000,10000000⟩ 4368468338559 1000000),
  (1211756635043000000,.equation 1 3 true),
  (61386219506217000000,.equation 5 10 true),
  (16963139927783000000,.equation 9 13 false)]]

theorem batch : (decide ((entire layout).length=2) &&
    accepts 0 layout.r layout.k (entire layout) tests)=true := by decide +kernel
theorem clear : Direct layout := direct batch
#print axioms clear
end Cases79.K8D338
