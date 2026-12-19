import Branches

open Linear78 Batch79
namespace Cases79.K8D703Root
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

def layout : Disk := ⟨7,8,(7,1),[7, 1, 2, 3],[[7, 3, 4, 5], [7, 5, 6, 0], [7, 0, 1]]⟩
theorem count : (roots layout).length=9 := by decide +kernel
end Cases79.K8D703Root
