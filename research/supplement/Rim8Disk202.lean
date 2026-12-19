import Branches

open Linear78 Batch79
namespace Section107.Rim8Disk202
set_option maxRecDepth 32768
set_option maxHeartbeats 1550000000

def layout : Disk := ⟨4,8,(5,4),[5, 4, 6],[[5, 6, 7], [0, 2, 4, 5], [0, 5, 7], [4, 3, 6], [6, 3, 7], [4, 2, 3], [0, 7, 3], [0, 1, 2]]⟩
def tests : List Proof := [
 ]

theorem batch : (decide ((entire layout).length=0) &&
    accepts 0 layout.r layout.k (entire layout) tests)=true := by decide +kernel
theorem clear : Direct layout := direct batch
#print axioms clear
end Section107.Rim8Disk202
