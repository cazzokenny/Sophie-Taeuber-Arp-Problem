import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step27_0F : List Faces := [[(7,0,5),(5,0,1),(5,1,2),(5,2,4),(4,2,3),(7,5,6)]]
def step27_0P : List Link := [(1,[5,6,7,0,1,2,3,4]),(12,[5,6,7,0,1,2,3,4]),(12,[5,6,7,0,1,2,3,4]),(14,[5,6,7,0,1,2,3,4]),(14,[5,6,7,0,1,2,3,4]),(18,[5,6,7,0,1,2,3,4]),(18,[5,6,7,0,1,2,3,4]),(31,[2,3,4,5,6,7,0,1]),(30,[2,3,4,5,6,7,0,1]),(30,[2,3,4,5,6,7,0,1]),(31,[2,3,4,5,6,7,0,1])]
theorem step27_0C : checkList 8 8 disks (part 8 8 step27_0F) step27_0P=true := by decide +kernel
theorem step27_0 : Good 8 8 disks step27_0F := chunk step27_0C

def step27_1F : List Faces := [[(7,0,5),(5,0,1),(5,1,3),(3,1,2),(5,3,4),(7,5,6)]]
def step27_1P : List Link := [(2,[5,6,7,0,1,2,3,4]),(15,[5,6,7,0,1,2,3,4]),(13,[5,6,7,0,1,2,3,4]),(13,[5,6,7,0,1,2,3,4]),(15,[5,6,7,0,1,2,3,4]),(19,[5,6,7,0,1,2,3,4]),(19,[5,6,7,0,1,2,3,4]),(61,[5,6,7,0,1,2,3,4]),(32,[5,6,7,0,1,2,3,4]),(32,[5,6,7,0,1,2,3,4]),(61,[5,6,7,0,1,2,3,4])]
theorem step27_1C : checkList 8 8 disks (part 8 8 step27_1F) step27_1P=true := by decide +kernel
theorem step27_1 : Good 8 8 disks step27_1F := chunk step27_1C

def step27_2F : List Faces := [[(7,0,5),(5,0,1),(5,1,4),(4,1,2),(4,2,3),(7,5,6)]]
def step27_2P : List Link := [(3,[5,6,7,0,1,2,3,4]),(16,[5,6,7,0,1,2,3,4]),(16,[5,6,7,0,1,2,3,4]),(14,[5,6,7,0,1,2,3,4]),(14,[5,6,7,0,1,2,3,4]),(20,[5,6,7,0,1,2,3,4]),(20,[5,6,7,0,1,2,3,4]),(55,[4,5,6,7,0,1,2,3]),(56,[4,5,6,7,0,1,2,3]),(56,[4,5,6,7,0,1,2,3]),(55,[4,5,6,7,0,1,2,3])]
theorem step27_2C : checkList 8 8 disks (part 8 8 step27_2F) step27_2P=true := by decide +kernel
theorem step27_2 : Good 8 8 disks step27_2F := chunk step27_2C

theorem batch27 : Good 8 8 disks f27 := (combine step27_0 (combine step27_1 step27_2))
#print axioms batch27

end Atlas91.G88
