import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step24_0F : List Faces := [[(7,0,4),(4,0,1),(4,1,3),(3,1,2),(7,4,6),(6,4,5)]]
def step24_0P : List Link := [(1,[4,5,6,7,0,1,2,3]),(31,[1,2,3,4,5,6,7,0]),(31,[1,2,3,4,5,6,7,0]),(12,[4,5,6,7,0,1,2,3]),(12,[4,5,6,7,0,1,2,3]),(14,[4,5,6,7,0,1,2,3]),(14,[4,5,6,7,0,1,2,3]),(30,[1,2,3,4,5,6,7,0]),(18,[4,5,6,7,0,1,2,3]),(18,[4,5,6,7,0,1,2,3]),(30,[1,2,3,4,5,6,7,0])]
theorem step24_0C : checkList 8 8 disks (part 8 8 step24_0F) step24_0P=true := by decide +kernel
theorem step24_0 : Good 8 8 disks step24_0F := chunk step24_0C

def step24_1F : List Faces := [[(7,0,4),(4,0,2),(2,0,1),(4,2,3),(7,4,5),(7,5,6)]]
def step24_1P : List Link := [(42,[7,0,1,2,3,4,5,6]),(61,[4,5,6,7,0,1,2,3]),(61,[4,5,6,7,0,1,2,3]),(56,[7,0,1,2,3,4,5,6]),(58,[7,0,1,2,3,4,5,6]),(58,[7,0,1,2,3,4,5,6]),(56,[7,0,1,2,3,4,5,6]),(33,[5,6,7,0,1,2,3,4]),(53,[7,0,1,2,3,4,5,6]),(53,[7,0,1,2,3,4,5,6]),(33,[5,6,7,0,1,2,3,4])]
theorem step24_1C : checkList 8 8 disks (part 8 8 step24_1F) step24_1P=true := by decide +kernel
theorem step24_1 : Good 8 8 disks step24_1F := chunk step24_1C

def step24_2F : List Faces := [[(7,0,4),(4,0,2),(2,0,1),(4,2,3),(7,4,6),(6,4,5)]]
def step24_2P : List Link := [(2,[4,5,6,7,0,1,2,3]),(61,[4,5,6,7,0,1,2,3]),(61,[4,5,6,7,0,1,2,3]),(15,[4,5,6,7,0,1,2,3]),(13,[4,5,6,7,0,1,2,3]),(13,[4,5,6,7,0,1,2,3]),(15,[4,5,6,7,0,1,2,3]),(32,[4,5,6,7,0,1,2,3]),(19,[4,5,6,7,0,1,2,3]),(19,[4,5,6,7,0,1,2,3]),(32,[4,5,6,7,0,1,2,3])]
theorem step24_2C : checkList 8 8 disks (part 8 8 step24_2F) step24_2P=true := by decide +kernel
theorem step24_2 : Good 8 8 disks step24_2F := chunk step24_2C

theorem batch24 : Good 8 8 disks f24 := (combine step24_0 (combine step24_1 step24_2))
#print axioms batch24

end Atlas91.G88
