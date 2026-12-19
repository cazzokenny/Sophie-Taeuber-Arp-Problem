import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step3_0F : List Faces := [[(7,0,1),(7,1,2),(7,2,6),(6,2,3),(6,3,4),(6,4,5)]]
def step3_0P : List Link := [(38,[6,7,0,1,2,3,4,5]),(27,[7,0,1,2,3,4,5,6]),(27,[7,0,1,2,3,4,5,6]),(28,[7,0,1,2,3,4,5,6]),(28,[7,0,1,2,3,4,5,6]),(20,[7,0,1,2,3,4,5,6]),(20,[7,0,1,2,3,4,5,6]),(45,[6,7,0,1,2,3,4,5]),(45,[6,7,0,1,2,3,4,5]),(47,[6,7,0,1,2,3,4,5]),(47,[6,7,0,1,2,3,4,5])]
theorem step3_0C : checkList 8 8 disks (part 8 8 step3_0F) step3_0P=true := by decide +kernel
theorem step3_0 : Good 8 8 disks step3_0F := chunk step3_0C

def step3_1F : List Faces := [[(7,0,1),(7,1,2),(7,2,6),(6,2,3),(6,3,5),(5,3,4)]]
def step3_1P : List Link := [(8,[3,4,5,6,7,0,1,2]),(27,[7,0,1,2,3,4,5,6]),(27,[7,0,1,2,3,4,5,6]),(29,[7,0,1,2,3,4,5,6]),(29,[7,0,1,2,3,4,5,6]),(21,[3,4,5,6,7,0,1,2]),(21,[3,4,5,6,7,0,1,2]),(29,[3,4,5,6,7,0,1,2]),(29,[3,4,5,6,7,0,1,2]),(27,[3,4,5,6,7,0,1,2]),(27,[3,4,5,6,7,0,1,2])]
theorem step3_1C : checkList 8 8 disks (part 8 8 step3_1F) step3_1P=true := by decide +kernel
theorem step3_1 : Good 8 8 disks step3_1F := chunk step3_1C

def step3_2F : List Faces := [[(7,0,1),(7,1,2),(7,2,6),(6,2,4),(4,2,3),(6,4,5)]]
def step3_2P : List Link := [(9,[7,0,1,2,3,4,5,6]),(30,[7,0,1,2,3,4,5,6]),(28,[7,0,1,2,3,4,5,6]),(28,[7,0,1,2,3,4,5,6]),(30,[7,0,1,2,3,4,5,6]),(24,[7,0,1,2,3,4,5,6]),(24,[7,0,1,2,3,4,5,6]),(33,[7,0,1,2,3,4,5,6]),(33,[7,0,1,2,3,4,5,6]),(34,[2,3,4,5,6,7,0,1]),(34,[2,3,4,5,6,7,0,1])]
theorem step3_2C : checkList 8 8 disks (part 8 8 step3_2F) step3_2P=true := by decide +kernel
theorem step3_2 : Good 8 8 disks step3_2F := chunk step3_2C

theorem batch3 : Good 8 8 disks f3 := (combine step3_0 (combine step3_1 step3_2))
#print axioms batch3

end Atlas91.G88
