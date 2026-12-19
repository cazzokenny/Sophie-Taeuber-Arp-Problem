import Branches

open Linear78 Batch79
namespace Section107.Rim7Disk27Root
set_option maxRecDepth 32768
set_option maxHeartbeats 1900000000

def layout : Disk := ⟨6,7,(6,3),[6, 3, 4],[[6, 4, 5], [0, 6, 5], [0, 3, 6], [0, 1, 2, 3]]⟩
theorem count : (roots layout).length=7 := by decide +kernel
end Section107.Rim7Disk27Root
