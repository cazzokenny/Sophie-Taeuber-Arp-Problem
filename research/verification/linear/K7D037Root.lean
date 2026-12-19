import Branches

open Linear78 Batch79
namespace Cases79.K7D037Root
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

def layout : Disk := ⟨4,7,(0,4),[0, 4, 5],[[4, 2, 5], [0, 5, 6], [5, 2, 6], [0, 1, 4], [4, 1, 2], [0, 6, 3], [6, 2, 3]]⟩
theorem count : (roots layout).length=7 := by decide +kernel
end Cases79.K7D037Root
