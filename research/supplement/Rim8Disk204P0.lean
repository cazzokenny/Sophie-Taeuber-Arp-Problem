import Rim8Disk204Root

open Linear78 Batch79
namespace Section107.Rim8Disk204P0
set_option maxRecDepth 32768
set_option maxHeartbeats 1950000000

open Section107.Rim8Disk204Root
def tests : List Proof := [
 ]

theorem batch : checked layout 0 0 tests=true := by decide +kernel
#print axioms batch
end Section107.Rim8Disk204P0
