import Branches

open Linear78 Batch79
namespace Cases79.K7D701Root
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

def layout : Disk := ⟨6,7,(6,2),[6, 2, 3, 4],[[6, 4, 5, 0], [6, 0, 1], [6, 1, 2]]⟩
theorem count : (roots layout).length=9 := by decide +kernel
end Cases79.K7D701Root
