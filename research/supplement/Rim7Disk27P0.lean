import Rim7Disk27Root

open Linear78 Batch79
namespace Section107.Rim7Disk27P0
set_option maxRecDepth 32768
set_option maxHeartbeats 1900000000

open Section107.Rim7Disk27Root
def tests : List Proof := [
 ]

theorem batch : checked layout 0 0 tests=true := by decide +kernel
#print axioms batch
end Section107.Rim7Disk27P0
