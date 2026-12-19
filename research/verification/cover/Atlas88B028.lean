import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step28_0F : List Faces := [[(7,0,5),(5,0,1),(5,1,4),(4,1,3),(3,1,2),(7,5,6)]]
def step28_0P : List Link := [(4,[1,2,3,4,5,6,7,0]),(16,[5,6,7,0,1,2,3,4]),(16,[5,6,7,0,1,2,3,4]),(15,[5,6,7,0,1,2,3,4]),(15,[5,6,7,0,1,2,3,4]),(21,[1,2,3,4,5,6,7,0]),(21,[1,2,3,4,5,6,7,0]),(16,[1,2,3,4,5,6,7,0]),(15,[1,2,3,4,5,6,7,0]),(15,[1,2,3,4,5,6,7,0]),(16,[1,2,3,4,5,6,7,0])]
theorem step28_0C : checkList 8 8 disks (part 8 8 step28_0F) step28_0P=true := by decide +kernel
theorem step28_0 : Good 8 8 disks step28_0F := chunk step28_0C

def step28_1F : List Faces := [[(7,0,5),(5,0,2),(2,0,1),(5,2,3),(5,3,4),(7,5,6)]]
def step28_1P : List Link := [(5,[5,6,7,0,1,2,3,4]),(22,[5,6,7,0,1,2,3,4]),(22,[5,6,7,0,1,2,3,4]),(23,[5,6,7,0,1,2,3,4]),(17,[5,6,7,0,1,2,3,4]),(17,[5,6,7,0,1,2,3,4]),(23,[5,6,7,0,1,2,3,4]),(51,[5,6,7,0,1,2,3,4]),(52,[5,6,7,0,1,2,3,4]),(52,[5,6,7,0,1,2,3,4]),(51,[5,6,7,0,1,2,3,4])]
theorem step28_1C : checkList 8 8 disks (part 8 8 step28_1F) step28_1P=true := by decide +kernel
theorem step28_1 : Good 8 8 disks step28_1F := chunk step28_1C

def step28_2F : List Faces := [[(7,0,5),(5,0,2),(2,0,1),(5,2,4),(4,2,3),(7,5,6)]]
def step28_2P : List Link := [(6,[5,6,7,0,1,2,3,4]),(22,[5,6,7,0,1,2,3,4]),(22,[5,6,7,0,1,2,3,4]),(24,[5,6,7,0,1,2,3,4]),(18,[5,6,7,0,1,2,3,4]),(18,[5,6,7,0,1,2,3,4]),(24,[5,6,7,0,1,2,3,4]),(25,[2,3,4,5,6,7,0,1]),(23,[2,3,4,5,6,7,0,1]),(23,[2,3,4,5,6,7,0,1]),(25,[2,3,4,5,6,7,0,1])]
theorem step28_2C : checkList 8 8 disks (part 8 8 step28_2F) step28_2P=true := by decide +kernel
theorem step28_2 : Good 8 8 disks step28_2F := chunk step28_2C

theorem batch28 : Good 8 8 disks f28 := (combine step28_0 (combine step28_1 step28_2))
#print axioms batch28

end Atlas91.G88
