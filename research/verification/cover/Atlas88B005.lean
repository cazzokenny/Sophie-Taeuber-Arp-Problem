import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step5_0F : List Faces := [[(7,0,1),(7,1,3),(3,1,2),(7,3,4),(7,4,6),(6,4,5)]]
def step5_0P : List Link := [(9,[4,5,6,7,0,1,2,3]),(34,[7,0,1,2,3,4,5,6]),(34,[7,0,1,2,3,4,5,6]),(33,[4,5,6,7,0,1,2,3]),(33,[4,5,6,7,0,1,2,3]),(24,[4,5,6,7,0,1,2,3]),(30,[4,5,6,7,0,1,2,3]),(30,[4,5,6,7,0,1,2,3]),(24,[4,5,6,7,0,1,2,3]),(28,[4,5,6,7,0,1,2,3]),(28,[4,5,6,7,0,1,2,3])]
theorem step5_0C : checkList 8 8 disks (part 8 8 step5_0F) step5_0P=true := by decide +kernel
theorem step5_0 : Good 8 8 disks step5_0F := chunk step5_0C

def step5_1F : List Faces := [[(7,0,1),(7,1,3),(3,1,2),(7,3,5),(5,3,4),(7,5,6)]]
def step5_1P : List Link := [(11,[3,4,5,6,7,0,1,2]),(32,[3,4,5,6,7,0,1,2]),(60,[7,0,1,2,3,4,5,6]),(60,[7,0,1,2,3,4,5,6]),(32,[3,4,5,6,7,0,1,2]),(35,[1,2,3,4,5,6,7,0]),(32,[7,0,1,2,3,4,5,6]),(32,[7,0,1,2,3,4,5,6]),(35,[1,2,3,4,5,6,7,0]),(60,[3,4,5,6,7,0,1,2]),(60,[3,4,5,6,7,0,1,2])]
theorem step5_1C : checkList 8 8 disks (part 8 8 step5_1F) step5_1P=true := by decide +kernel
theorem step5_1 : Good 8 8 disks step5_1F := chunk step5_1C

def step5_2F : List Faces := [[(7,0,1),(7,1,3),(3,1,2),(7,3,6),(6,3,4),(6,4,5)]]
def step5_2P : List Link := [(42,[6,7,0,1,2,3,4,5]),(61,[3,4,5,6,7,0,1,2]),(61,[3,4,5,6,7,0,1,2]),(33,[4,5,6,7,0,1,2,3]),(33,[4,5,6,7,0,1,2,3]),(53,[6,7,0,1,2,3,4,5]),(56,[6,7,0,1,2,3,4,5]),(56,[6,7,0,1,2,3,4,5]),(53,[6,7,0,1,2,3,4,5]),(58,[6,7,0,1,2,3,4,5]),(58,[6,7,0,1,2,3,4,5])]
theorem step5_2C : checkList 8 8 disks (part 8 8 step5_2F) step5_2P=true := by decide +kernel
theorem step5_2 : Good 8 8 disks step5_2F := chunk step5_2C

theorem batch5 : Good 8 8 disks f5 := (combine step5_0 (combine step5_1 step5_2))
#print axioms batch5

end Atlas91.G88
