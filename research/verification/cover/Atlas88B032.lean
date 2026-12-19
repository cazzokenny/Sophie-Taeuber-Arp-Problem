import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step32_0F : List Faces := [[(7,0,6),(6,0,1),(6,1,2),(6,2,3),(6,3,5),(5,3,4)]]
def step32_0P : List Link := [(1,[6,7,0,1,2,3,4,5]),(12,[6,7,0,1,2,3,4,5]),(12,[6,7,0,1,2,3,4,5]),(14,[6,7,0,1,2,3,4,5]),(14,[6,7,0,1,2,3,4,5]),(18,[6,7,0,1,2,3,4,5]),(18,[6,7,0,1,2,3,4,5]),(30,[3,4,5,6,7,0,1,2]),(30,[3,4,5,6,7,0,1,2]),(31,[3,4,5,6,7,0,1,2]),(31,[3,4,5,6,7,0,1,2])]
theorem step32_0C : checkList 8 8 disks (part 8 8 step32_0F) step32_0P=true := by decide +kernel
theorem step32_0 : Good 8 8 disks step32_0F := chunk step32_0C

def step32_1F : List Faces := [[(7,0,6),(6,0,1),(6,1,2),(6,2,4),(4,2,3),(6,4,5)]]
def step32_1P : List Link := [(2,[6,7,0,1,2,3,4,5]),(15,[6,7,0,1,2,3,4,5]),(13,[6,7,0,1,2,3,4,5]),(13,[6,7,0,1,2,3,4,5]),(15,[6,7,0,1,2,3,4,5]),(19,[6,7,0,1,2,3,4,5]),(19,[6,7,0,1,2,3,4,5]),(32,[6,7,0,1,2,3,4,5]),(32,[6,7,0,1,2,3,4,5]),(61,[6,7,0,1,2,3,4,5]),(61,[6,7,0,1,2,3,4,5])]
theorem step32_1C : checkList 8 8 disks (part 8 8 step32_1F) step32_1P=true := by decide +kernel
theorem step32_1 : Good 8 8 disks step32_1F := chunk step32_1C

def step32_2F : List Faces := [[(7,0,6),(6,0,1),(6,1,2),(6,2,5),(5,2,3),(5,3,4)]]
def step32_2P : List Link := [(3,[6,7,0,1,2,3,4,5]),(16,[6,7,0,1,2,3,4,5]),(16,[6,7,0,1,2,3,4,5]),(14,[6,7,0,1,2,3,4,5]),(14,[6,7,0,1,2,3,4,5]),(20,[6,7,0,1,2,3,4,5]),(20,[6,7,0,1,2,3,4,5]),(56,[5,6,7,0,1,2,3,4]),(56,[5,6,7,0,1,2,3,4]),(55,[5,6,7,0,1,2,3,4]),(55,[5,6,7,0,1,2,3,4])]
theorem step32_2C : checkList 8 8 disks (part 8 8 step32_2F) step32_2P=true := by decide +kernel
theorem step32_2 : Good 8 8 disks step32_2F := chunk step32_2C

theorem batch32 : Good 8 8 disks f32 := (combine step32_0 (combine step32_1 step32_2))
#print axioms batch32

end Atlas91.G88
