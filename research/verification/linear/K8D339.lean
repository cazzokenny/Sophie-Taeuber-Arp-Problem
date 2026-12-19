import Branches

open Linear78 Batch79
namespace Cases79.K8D339
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

def layout : Disk := ⟨8,8,(6,7),[6, 7, 0],[[4, 5, 6, 0], [1, 2, 4, 0], [3, 4, 2]]⟩
def tests : List Proof := [
 [(57505440546753,.cut 5 ⟨1,1,0,0,0,1⟩ 866025 1000000),
  (11547011,.cut 2 ⟨364363,10000000,10000000,3481174,-1339750,-975387⟩ 6392655034699 1000000),
  (11547011,.cut 0 ⟨10000000,10000000,975387,-364363,-1339750,3206401⟩ 6827315633607 1000000),
  (16793508,.cut 7 ⟨10000000,1875000,-8125000,-8125000,1875000,10000000⟩ 2296396633859 1000000),
  (5112271,.cut 3 ⟨-3481174,6518826,10000000,10000000,5179076,-4820924⟩ 7116336341627 1000000),
  (77730463153753000000,.equation 1 4 false),
  (26017613176671000000,.equation 5 10 false),
  (31487827370082000000,.equation 9 13 true)]]

theorem batch : (decide ((entire layout).length=1) &&
    accepts 0 layout.r layout.k (entire layout) tests)=true := by decide +kernel
theorem clear : Direct layout := direct batch
#print axioms clear
end Cases79.K8D339
