import Branches

open Linear78 Batch79
namespace Section107.Rim8Disk205Root
set_option maxRecDepth 32768
set_option maxHeartbeats 1950000000

def layout : Disk := ⟨4,8,(4,5),[4, 5, 7],[[6, 4, 7], [5, 3, 7], [6, 7, 3], [4, 2, 5], [5, 2, 3], [0, 4, 6], [0, 1, 2, 4], [0, 6, 3]]⟩
theorem count : (roots layout).length=7 := by decide +kernel
end Section107.Rim8Disk205Root
