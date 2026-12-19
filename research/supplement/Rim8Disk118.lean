import Branches

open Linear78 Batch79
namespace Section107.Rim8Disk118
set_option maxRecDepth 32768
set_option maxHeartbeats 1550000000

def layout : Disk := ⟨7,8,(7,4),[7, 4, 5],[[7, 5, 6], [0, 7, 6], [0, 4, 7], [0, 1, 2, 3, 4]]⟩
def tests : List Proof := [
 ]

theorem batch : (decide ((entire layout).length=0) &&
    accepts 0 layout.r layout.k (entire layout) tests)=true := by decide +kernel
theorem clear : Direct layout := direct batch
#print axioms clear
end Section107.Rim8Disk118
