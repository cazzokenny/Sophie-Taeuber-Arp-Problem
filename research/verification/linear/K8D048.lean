import Branches

open Linear78 Batch79
namespace Cases79.K8D048
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

def layout : Disk := ⟨8,8,(0,1),[0, 1, 2],[[0, 2, 3, 4], [0, 4, 6, 7], [6, 4, 5]]⟩
def tests : List Proof := [
 [(42576592887175,.cut 7 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (10000000,.cut 4 ⟨219331,10000000,10000000,3368999,0,219331⟩ 6731443701279 1000000),
  (8838266,.cut 5 ⟨-5700680,4299320,10000000,10000000,3203284,-6796716⟩ 4545097848266 1000000),
  (10224249,.cut 2 ⟨10000000,9780669,-219331,-219331,0,3876276⟩ 6604628516770 1000000),
  (16696129,.cut 1 ⟨10000000,1875000,-8125000,-8125000,1875000,10000000⟩ 2296396633859 1000000),
  (73881833779120000000,.equation 0 4 false),
  (31305240891945000000,.equation 3 10 false),
  (31305238091331000000,.equation 7 13 true)]]

theorem batch : (decide ((entire layout).length=1) &&
    accepts 0 layout.r layout.k (entire layout) tests)=true := by decide +kernel
theorem clear : Direct layout := direct batch
#print axioms clear
end Cases79.K8D048
