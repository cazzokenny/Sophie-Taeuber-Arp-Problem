import Branches

open Linear78 Batch79
namespace Cases79.K7D700Root
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

def layout : Disk := ⟨6,7,(6,3),[6, 3, 4, 5, 0],[[6, 0, 1], [6, 1, 2], [6, 2, 3]]⟩
theorem count : (roots layout).length=3 := by decide +kernel
end Cases79.K7D700Root
