import Branches

open Linear78 Batch79
namespace Section107.Rim8Disk181
set_option maxRecDepth 32768
set_option maxHeartbeats 1550000000

def layout : Disk := ⟨5,8,(5,6),[5, 6, 7],[[5, 3, 6], [0, 5, 7], [0, 1, 2, 3, 5], [6, 4, 7], [6, 3, 4], [0, 7, 4]]⟩
def tests : List Proof := [
 ]

theorem batch : (decide ((entire layout).length=0) &&
    accepts 0 layout.r layout.k (entire layout) tests)=true := by decide +kernel
theorem clear : Direct layout := direct batch
#print axioms clear
end Section107.Rim8Disk181
