import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step37_0F : List Faces := [[(7,0,6),(6,0,2),(2,0,1),(6,2,4),(4,2,3),(6,4,5)]]
def step37_0P : List Link := [(11,[2,3,4,5,6,7,0,1]),(32,[2,3,4,5,6,7,0,1]),(60,[6,7,0,1,2,3,4,5]),(60,[6,7,0,1,2,3,4,5]),(32,[2,3,4,5,6,7,0,1]),(35,[0,1,2,3,4,5,6,7]),(32,[6,7,0,1,2,3,4,5]),(32,[6,7,0,1,2,3,4,5]),(35,[0,1,2,3,4,5,6,7]),(60,[2,3,4,5,6,7,0,1]),(60,[2,3,4,5,6,7,0,1])]
theorem step37_0C : checkList 8 8 disks (part 8 8 step37_0F) step37_0P=true := by decide +kernel
theorem step37_0 : Good 8 8 disks step37_0F := chunk step37_0C

def step37_1F : List Faces := [[(7,0,6),(6,0,2),(2,0,1),(6,2,5),(5,2,3),(5,3,4)]]
def step37_1P : List Link := [(42,[5,6,7,0,1,2,3,4]),(61,[2,3,4,5,6,7,0,1]),(61,[2,3,4,5,6,7,0,1]),(33,[3,4,5,6,7,0,1,2]),(33,[3,4,5,6,7,0,1,2]),(53,[5,6,7,0,1,2,3,4]),(56,[5,6,7,0,1,2,3,4]),(56,[5,6,7,0,1,2,3,4]),(53,[5,6,7,0,1,2,3,4]),(58,[5,6,7,0,1,2,3,4]),(58,[5,6,7,0,1,2,3,4])]
theorem step37_1C : checkList 8 8 disks (part 8 8 step37_1F) step37_1P=true := by decide +kernel
theorem step37_1 : Good 8 8 disks step37_1F := chunk step37_1C

def step37_2F : List Faces := [[(7,0,6),(6,0,2),(2,0,1),(6,2,5),(5,2,4),(4,2,3)]]
def step37_2P : List Link := [(2,[2,3,4,5,6,7,0,1]),(61,[2,3,4,5,6,7,0,1]),(61,[2,3,4,5,6,7,0,1]),(32,[2,3,4,5,6,7,0,1]),(32,[2,3,4,5,6,7,0,1]),(19,[2,3,4,5,6,7,0,1]),(15,[2,3,4,5,6,7,0,1]),(15,[2,3,4,5,6,7,0,1]),(19,[2,3,4,5,6,7,0,1]),(13,[2,3,4,5,6,7,0,1]),(13,[2,3,4,5,6,7,0,1])]
theorem step37_2C : checkList 8 8 disks (part 8 8 step37_2F) step37_2P=true := by decide +kernel
theorem step37_2 : Good 8 8 disks step37_2F := chunk step37_2C

theorem batch37 : Good 8 8 disks f37 := (combine step37_0 (combine step37_1 step37_2))
#print axioms batch37

end Atlas91.G88
