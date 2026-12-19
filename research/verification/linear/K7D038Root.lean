import Branches

open Linear78 Batch79
namespace Cases79.K7D038Root
set_option maxRecDepth 32768
set_option maxHeartbeats 250000000

def layout : Disk := ⟨4,7,(5,4),[5, 4, 6],[[5, 6, 3], [0, 4, 5], [0, 5, 3], [4, 2, 6], [6, 2, 3], [0, 1, 4], [4, 1, 2]]⟩
theorem count : (roots layout).length=7 := by decide +kernel
end Cases79.K7D038Root
