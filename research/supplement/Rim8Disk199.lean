import Branches

open Linear78 Batch79
namespace Section107.Rim8Disk199
set_option maxRecDepth 32768
set_option maxHeartbeats 1550000000

def layout : Disk := ⟨4,8,(4,5),[4, 5, 6],[[5, 7, 6], [4, 2, 3, 5], [5, 3, 7], [0, 4, 6], [0, 6, 7], [7, 3, 0], [0, 2, 4], [0, 1, 2]]⟩
def tests : List Proof := [
 ]

theorem batch : (decide ((entire layout).length=0) &&
    accepts 0 layout.r layout.k (entire layout) tests)=true := by decide +kernel
theorem clear : Direct layout := direct batch
#print axioms clear
end Section107.Rim8Disk199
