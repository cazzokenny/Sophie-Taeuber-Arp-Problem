import Branches

open Linear78 Batch79
namespace Cases79.K7D702Root
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

def layout : Disk := ⟨6,7,(6,1),[6, 1, 2, 3],[[6, 3, 4], [6, 4, 5, 0], [6, 0, 1]]⟩
theorem count : (roots layout).length=9 := by decide +kernel
end Cases79.K7D702Root
