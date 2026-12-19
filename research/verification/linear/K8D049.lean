import Branches

open Linear78 Batch79
namespace Cases79.K8D049
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

def layout : Disk := ⟨8,8,(7,4),[7, 4, 5, 6],[[0, 4, 7], [0, 2, 3, 4], [0, 1, 2]]⟩
def tests : List Proof := [
 [(1,.cut 6 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (1,.cut 2 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (1000000,.rim 4),
  (1000000,.equation 2 3 true)],
 [(100000000000000,.cut 5 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (8661641,.cut 1 ⟨10000000,1875000,-8125000,-3214750,6785250,10000000⟩ 4368468338559 1000000),
  (4259614281847,.cut 2 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (6249999999999998634,.width 4 0),
  (11055153,.cut 2 ⟨10000000,3750000,-6250000,-1339750,4910250,8125000⟩ 4660497224009 1000000),
  (11547011,.cut 7 ⟨-535250,-1339750,-804500,9195500,10000000,4375000⟩ 6068012957303 1000000),
  (41228603454847000000,.equation 2 3 true),
  (58771399595250000000,.equation 6 7 false),
  (2012750021856,.equation 8 10 false)]]

theorem batch : (decide ((entire layout).length=2) &&
    accepts 0 layout.r layout.k (entire layout) tests)=true := by decide +kernel
theorem clear : Direct layout := direct batch
#print axioms clear
end Cases79.K8D049
