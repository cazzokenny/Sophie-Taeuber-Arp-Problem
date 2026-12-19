import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step8_0F : List Faces := [[(7,0,1),(7,1,5),(5,1,2),(5,2,4),(4,2,3),(7,5,6)]]
def step8_0P : List Link := [(9,[2,3,4,5,6,7,0,1]),(34,[5,6,7,0,1,2,3,4]),(34,[5,6,7,0,1,2,3,4]),(33,[2,3,4,5,6,7,0,1]),(33,[2,3,4,5,6,7,0,1]),(28,[2,3,4,5,6,7,0,1]),(24,[2,3,4,5,6,7,0,1]),(24,[2,3,4,5,6,7,0,1]),(28,[2,3,4,5,6,7,0,1]),(30,[2,3,4,5,6,7,0,1]),(30,[2,3,4,5,6,7,0,1])]
theorem step8_0C : checkList 8 8 disks (part 8 8 step8_0F) step8_0P=true := by decide +kernel
theorem step8_0 : Good 8 8 disks step8_0F := chunk step8_0C

def step8_1F : List Faces := [[(7,0,1),(7,1,5),(5,1,3),(3,1,2),(5,3,4),(7,5,6)]]
def step8_1P : List Link := [(11,[1,2,3,4,5,6,7,0]),(32,[1,2,3,4,5,6,7,0]),(60,[5,6,7,0,1,2,3,4]),(60,[5,6,7,0,1,2,3,4]),(32,[1,2,3,4,5,6,7,0]),(60,[1,2,3,4,5,6,7,0]),(35,[1,2,3,4,5,6,7,0]),(35,[1,2,3,4,5,6,7,0]),(60,[1,2,3,4,5,6,7,0]),(32,[5,6,7,0,1,2,3,4]),(32,[5,6,7,0,1,2,3,4])]
theorem step8_1C : checkList 8 8 disks (part 8 8 step8_1F) step8_1P=true := by decide +kernel
theorem step8_1 : Good 8 8 disks step8_1F := chunk step8_1C

def step8_2F : List Faces := [[(7,0,1),(7,1,5),(5,1,4),(4,1,2),(4,2,3),(7,5,6)]]
def step8_2P : List Link := [(42,[4,5,6,7,0,1,2,3]),(61,[1,2,3,4,5,6,7,0]),(61,[1,2,3,4,5,6,7,0]),(33,[2,3,4,5,6,7,0,1]),(33,[2,3,4,5,6,7,0,1]),(58,[4,5,6,7,0,1,2,3]),(53,[4,5,6,7,0,1,2,3]),(53,[4,5,6,7,0,1,2,3]),(58,[4,5,6,7,0,1,2,3]),(56,[4,5,6,7,0,1,2,3]),(56,[4,5,6,7,0,1,2,3])]
theorem step8_2C : checkList 8 8 disks (part 8 8 step8_2F) step8_2P=true := by decide +kernel
theorem step8_2 : Good 8 8 disks step8_2F := chunk step8_2C

theorem batch8 : Good 8 8 disks f8 := (combine step8_0 (combine step8_1 step8_2))
#print axioms batch8

end Atlas91.G88
