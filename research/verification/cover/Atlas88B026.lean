import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step26_0F : List Faces := [[(7,0,4),(4,0,3),(3,0,2),(2,0,1),(7,4,6),(6,4,5)]]
def step26_0P : List Link := [(4,[0,1,2,3,4,5,6,7]),(16,[0,1,2,3,4,5,6,7]),(16,[0,1,2,3,4,5,6,7]),(16,[4,5,6,7,0,1,2,3]),(16,[4,5,6,7,0,1,2,3]),(15,[4,5,6,7,0,1,2,3]),(15,[4,5,6,7,0,1,2,3]),(15,[0,1,2,3,4,5,6,7]),(21,[0,1,2,3,4,5,6,7]),(21,[0,1,2,3,4,5,6,7]),(15,[0,1,2,3,4,5,6,7])]
theorem step26_0C : checkList 8 8 disks (part 8 8 step26_0F) step26_0P=true := by decide +kernel
theorem step26_0 : Good 8 8 disks step26_0F := chunk step26_0C

def step26_1F : List Faces := [[(7,0,5),(5,0,1),(5,1,2),(5,2,3),(5,3,4),(7,5,6)]]
def step26_1P : List Link := [(0,[5,6,7,0,1,2,3,4]),(12,[5,6,7,0,1,2,3,4]),(12,[5,6,7,0,1,2,3,4]),(13,[5,6,7,0,1,2,3,4]),(13,[5,6,7,0,1,2,3,4]),(17,[5,6,7,0,1,2,3,4]),(17,[5,6,7,0,1,2,3,4]),(43,[5,6,7,0,1,2,3,4]),(44,[5,6,7,0,1,2,3,4]),(44,[5,6,7,0,1,2,3,4]),(43,[5,6,7,0,1,2,3,4])]
theorem step26_1C : checkList 8 8 disks (part 8 8 step26_1F) step26_1P=true := by decide +kernel
theorem step26_1 : Good 8 8 disks step26_1F := chunk step26_1C

theorem batch26 : Good 8 8 disks f26 := (combine step26_0 step26_1)
#print axioms batch26

end Atlas91.G88
