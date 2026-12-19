import Branches

open Linear78 Batch79
namespace Section107.Rim8Disk204Root
set_option maxRecDepth 32768
set_option maxHeartbeats 1950000000

def layout : Disk := ⟨4,8,(4,5),[4, 5, 6],[[6, 5, 7], [0, 4, 6], [0, 6, 7], [4, 2, 5], [0, 1, 2, 4], [5, 3, 7], [5, 2, 3], [0, 7, 3]]⟩
theorem count : (roots layout).length=7 := by decide +kernel
end Section107.Rim8Disk204Root
