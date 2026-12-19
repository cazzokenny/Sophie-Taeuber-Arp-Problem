import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step38_0F : List Faces := [[(7,0,6),(6,0,3),(3,0,1),(3,1,2),(6,3,4),(6,4,5)]]
def step38_0P : List Link := [(40,[3,4,5,6,7,0,1,2]),(51,[3,4,5,6,7,0,1,2]),(51,[3,4,5,6,7,0,1,2]),(54,[6,7,0,1,2,3,4,5]),(54,[6,7,0,1,2,3,4,5]),(53,[3,4,5,6,7,0,1,2]),(52,[6,7,0,1,2,3,4,5]),(52,[6,7,0,1,2,3,4,5]),(53,[3,4,5,6,7,0,1,2]),(48,[3,4,5,6,7,0,1,2]),(48,[3,4,5,6,7,0,1,2])]
theorem step38_0C : checkList 8 8 disks (part 8 8 step38_0F) step38_0P=true := by decide +kernel
theorem step38_0 : Good 8 8 disks step38_0F := chunk step38_0C

def step38_1F : List Faces := [[(7,0,6),(6,0,3),(3,0,1),(3,1,2),(6,3,5),(5,3,4)]]
def step38_1P : List Link := [(5,[3,4,5,6,7,0,1,2]),(51,[3,4,5,6,7,0,1,2]),(51,[3,4,5,6,7,0,1,2]),(22,[3,4,5,6,7,0,1,2]),(22,[3,4,5,6,7,0,1,2]),(52,[3,4,5,6,7,0,1,2]),(23,[3,4,5,6,7,0,1,2]),(23,[3,4,5,6,7,0,1,2]),(52,[3,4,5,6,7,0,1,2]),(17,[3,4,5,6,7,0,1,2]),(17,[3,4,5,6,7,0,1,2])]
theorem step38_1C : checkList 8 8 disks (part 8 8 step38_1F) step38_1P=true := by decide +kernel
theorem step38_1 : Good 8 8 disks step38_1F := chunk step38_1C

def step38_2F : List Faces := [[(7,0,6),(6,0,3),(3,0,2),(2,0,1),(6,3,4),(6,4,5)]]
def step38_2P : List Link := [(7,[0,1,2,3,4,5,6,7]),(25,[0,1,2,3,4,5,6,7]),(25,[0,1,2,3,4,5,6,7]),(54,[6,7,0,1,2,3,4,5]),(54,[6,7,0,1,2,3,4,5]),(19,[0,1,2,3,4,5,6,7]),(49,[6,7,0,1,2,3,4,5]),(49,[6,7,0,1,2,3,4,5]),(19,[0,1,2,3,4,5,6,7]),(26,[0,1,2,3,4,5,6,7]),(26,[0,1,2,3,4,5,6,7])]
theorem step38_2C : checkList 8 8 disks (part 8 8 step38_2F) step38_2P=true := by decide +kernel
theorem step38_2 : Good 8 8 disks step38_2F := chunk step38_2C

theorem batch38 : Good 8 8 disks f38 := (combine step38_0 (combine step38_1 step38_2))
#print axioms batch38

end Atlas91.G88
