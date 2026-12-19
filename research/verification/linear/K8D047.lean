import Branches

open Linear78 Batch79
namespace Cases79.K8D047
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

def layout : Disk := ⟨8,8,(0,1),[0, 1, 2],[[0, 2, 3, 4], [0, 4, 5, 7], [7, 5, 6]]⟩
def tests : List Proof := [
 [(62500,.width 5 2),
  (1000000,.rim 4),
  (1,.cut 2 ⟨1,1,0,0,0,1⟩ 866025 1000000)],
 [(10825322594613,.cut 5 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (6249999999999999633,.width 4 0),
  (89174677405387,.cut 7 ⟨1,1,1,0,0,0⟩ 866025 1000000),
  (11547011,.cut 2 ⟨10000000,8660250,-1339750,-1339750,0,8125000⟩ 7322105489329 1000000),
  (5773505,.cut 1 ⟨10000000,1875000,-8125000,-8125000,1875000,10000000⟩ 2296396633859 1000000),
  (78349354810774000000,.equation 0 5 true),
  (10825322594613000000,.equation 3 10 false),
  (10825323030387000000,.equation 7 13 true)]]

theorem batch : (decide ((entire layout).length=2) &&
    accepts 0 layout.r layout.k (entire layout) tests)=true := by decide +kernel
theorem clear : Direct layout := direct batch
#print axioms clear
end Cases79.K8D047
