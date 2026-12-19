import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step6_0F : List Faces := [[(7,0,1),(7,1,3),(3,1,2),(7,3,6),(6,3,5),(5,3,4)]]
def step6_0P : List Link := [(2,[3,4,5,6,7,0,1,2]),(61,[3,4,5,6,7,0,1,2]),(61,[3,4,5,6,7,0,1,2]),(32,[3,4,5,6,7,0,1,2]),(32,[3,4,5,6,7,0,1,2]),(19,[3,4,5,6,7,0,1,2]),(15,[3,4,5,6,7,0,1,2]),(15,[3,4,5,6,7,0,1,2]),(19,[3,4,5,6,7,0,1,2]),(13,[3,4,5,6,7,0,1,2]),(13,[3,4,5,6,7,0,1,2])]
theorem step6_0C : checkList 8 8 disks (part 8 8 step6_0F) step6_0P=true := by decide +kernel
theorem step6_0 : Good 8 8 disks step6_0F := chunk step6_0C

def step6_1F : List Faces := [[(7,0,1),(7,1,4),(4,1,2),(4,2,3),(7,4,5),(7,5,6)]]
def step6_1P : List Link := [(40,[4,5,6,7,0,1,2,3]),(51,[4,5,6,7,0,1,2,3]),(51,[4,5,6,7,0,1,2,3]),(54,[7,0,1,2,3,4,5,6]),(54,[7,0,1,2,3,4,5,6]),(53,[4,5,6,7,0,1,2,3]),(52,[7,0,1,2,3,4,5,6]),(52,[7,0,1,2,3,4,5,6]),(53,[4,5,6,7,0,1,2,3]),(48,[4,5,6,7,0,1,2,3]),(48,[4,5,6,7,0,1,2,3])]
theorem step6_1C : checkList 8 8 disks (part 8 8 step6_1F) step6_1P=true := by decide +kernel
theorem step6_1 : Good 8 8 disks step6_1F := chunk step6_1C

def step6_2F : List Faces := [[(7,0,1),(7,1,4),(4,1,2),(4,2,3),(7,4,6),(6,4,5)]]
def step6_2P : List Link := [(5,[4,5,6,7,0,1,2,3]),(51,[4,5,6,7,0,1,2,3]),(51,[4,5,6,7,0,1,2,3]),(22,[4,5,6,7,0,1,2,3]),(22,[4,5,6,7,0,1,2,3]),(52,[4,5,6,7,0,1,2,3]),(23,[4,5,6,7,0,1,2,3]),(23,[4,5,6,7,0,1,2,3]),(52,[4,5,6,7,0,1,2,3]),(17,[4,5,6,7,0,1,2,3]),(17,[4,5,6,7,0,1,2,3])]
theorem step6_2C : checkList 8 8 disks (part 8 8 step6_2F) step6_2P=true := by decide +kernel
theorem step6_2 : Good 8 8 disks step6_2F := chunk step6_2C

theorem batch6 : Good 8 8 disks f6 := (combine step6_0 (combine step6_1 step6_2))
#print axioms batch6

end Atlas91.G88
