import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step1_0F : List Faces := [[(7,0,1),(7,1,2),(7,2,3),(7,3,6),(6,3,4),(6,4,5)]]
def step1_0P : List Link := [(3,[7,0,1,2,3,4,5,6]),(16,[7,0,1,2,3,4,5,6]),(16,[7,0,1,2,3,4,5,6]),(14,[7,0,1,2,3,4,5,6]),(14,[7,0,1,2,3,4,5,6]),(20,[7,0,1,2,3,4,5,6]),(20,[7,0,1,2,3,4,5,6]),(56,[6,7,0,1,2,3,4,5]),(56,[6,7,0,1,2,3,4,5]),(55,[6,7,0,1,2,3,4,5]),(55,[6,7,0,1,2,3,4,5])]
theorem step1_0C : checkList 8 8 disks (part 8 8 step1_0F) step1_0P=true := by decide +kernel
theorem step1_0 : Good 8 8 disks step1_0F := chunk step1_0C

def step1_1F : List Faces := [[(7,0,1),(7,1,2),(7,2,3),(7,3,6),(6,3,5),(5,3,4)]]
def step1_1P : List Link := [(4,[3,4,5,6,7,0,1,2]),(16,[7,0,1,2,3,4,5,6]),(16,[7,0,1,2,3,4,5,6]),(15,[7,0,1,2,3,4,5,6]),(15,[7,0,1,2,3,4,5,6]),(21,[3,4,5,6,7,0,1,2]),(21,[3,4,5,6,7,0,1,2]),(15,[3,4,5,6,7,0,1,2]),(15,[3,4,5,6,7,0,1,2]),(16,[3,4,5,6,7,0,1,2]),(16,[3,4,5,6,7,0,1,2])]
theorem step1_1C : checkList 8 8 disks (part 8 8 step1_1F) step1_1P=true := by decide +kernel
theorem step1_1 : Good 8 8 disks step1_1F := chunk step1_1C

def step1_2F : List Faces := [[(7,0,1),(7,1,2),(7,2,4),(4,2,3),(7,4,5),(7,5,6)]]
def step1_2P : List Link := [(5,[7,0,1,2,3,4,5,6]),(22,[7,0,1,2,3,4,5,6]),(22,[7,0,1,2,3,4,5,6]),(23,[7,0,1,2,3,4,5,6]),(17,[7,0,1,2,3,4,5,6]),(17,[7,0,1,2,3,4,5,6]),(23,[7,0,1,2,3,4,5,6]),(52,[7,0,1,2,3,4,5,6]),(52,[7,0,1,2,3,4,5,6]),(51,[7,0,1,2,3,4,5,6]),(51,[7,0,1,2,3,4,5,6])]
theorem step1_2C : checkList 8 8 disks (part 8 8 step1_2F) step1_2P=true := by decide +kernel
theorem step1_2 : Good 8 8 disks step1_2F := chunk step1_2C

theorem batch1 : Good 8 8 disks f1 := (combine step1_0 (combine step1_1 step1_2))
#print axioms batch1

end Atlas91.G88
