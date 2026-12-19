import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step21_0F : List Faces := [[(7,0,3),(3,0,2),(2,0,1),(7,3,4),(7,4,5),(7,5,6)]]
def step21_0P : List Link := [(38,[7,0,1,2,3,4,5,6]),(27,[0,1,2,3,4,5,6,7]),(27,[0,1,2,3,4,5,6,7]),(28,[0,1,2,3,4,5,6,7]),(28,[0,1,2,3,4,5,6,7]),(47,[7,0,1,2,3,4,5,6]),(47,[7,0,1,2,3,4,5,6]),(20,[0,1,2,3,4,5,6,7]),(45,[7,0,1,2,3,4,5,6]),(45,[7,0,1,2,3,4,5,6]),(20,[0,1,2,3,4,5,6,7])]
theorem step21_0C : checkList 8 8 disks (part 8 8 step21_0F) step21_0P=true := by decide +kernel
theorem step21_0 : Good 8 8 disks step21_0F := chunk step21_0C

def step21_1F : List Faces := [[(7,0,3),(3,0,2),(2,0,1),(7,3,4),(7,4,6),(6,4,5)]]
def step21_1P : List Link := [(8,[0,1,2,3,4,5,6,7]),(27,[0,1,2,3,4,5,6,7]),(27,[0,1,2,3,4,5,6,7]),(29,[0,1,2,3,4,5,6,7]),(29,[0,1,2,3,4,5,6,7]),(27,[4,5,6,7,0,1,2,3]),(27,[4,5,6,7,0,1,2,3]),(21,[0,1,2,3,4,5,6,7]),(29,[4,5,6,7,0,1,2,3]),(29,[4,5,6,7,0,1,2,3]),(21,[0,1,2,3,4,5,6,7])]
theorem step21_1C : checkList 8 8 disks (part 8 8 step21_1F) step21_1P=true := by decide +kernel
theorem step21_1 : Good 8 8 disks step21_1F := chunk step21_1C

def step21_2F : List Faces := [[(7,0,3),(3,0,2),(2,0,1),(7,3,5),(5,3,4),(7,5,6)]]
def step21_2P : List Link := [(9,[0,1,2,3,4,5,6,7]),(30,[0,1,2,3,4,5,6,7]),(28,[0,1,2,3,4,5,6,7]),(28,[0,1,2,3,4,5,6,7]),(30,[0,1,2,3,4,5,6,7]),(34,[3,4,5,6,7,0,1,2]),(34,[3,4,5,6,7,0,1,2]),(24,[0,1,2,3,4,5,6,7]),(33,[0,1,2,3,4,5,6,7]),(33,[0,1,2,3,4,5,6,7]),(24,[0,1,2,3,4,5,6,7])]
theorem step21_2C : checkList 8 8 disks (part 8 8 step21_2F) step21_2P=true := by decide +kernel
theorem step21_2 : Good 8 8 disks step21_2F := chunk step21_2C

theorem batch21 : Good 8 8 disks f21 := (combine step21_0 (combine step21_1 step21_2))
#print axioms batch21

end Atlas91.G88
