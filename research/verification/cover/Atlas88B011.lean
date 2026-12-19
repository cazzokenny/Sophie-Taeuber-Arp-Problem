import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step11_0F : List Faces := [[(7,0,1),(7,1,6),(6,1,3),(3,1,2),(6,3,4),(6,4,5)]]
def step11_0P : List Link := [(40,[6,7,0,1,2,3,4,5]),(54,[1,2,3,4,5,6,7,0]),(54,[1,2,3,4,5,6,7,0]),(52,[1,2,3,4,5,6,7,0]),(48,[6,7,0,1,2,3,4,5]),(48,[6,7,0,1,2,3,4,5]),(52,[1,2,3,4,5,6,7,0]),(53,[6,7,0,1,2,3,4,5]),(53,[6,7,0,1,2,3,4,5]),(51,[6,7,0,1,2,3,4,5]),(51,[6,7,0,1,2,3,4,5])]
theorem step11_0C : checkList 8 8 disks (part 8 8 step11_0F) step11_0P=true := by decide +kernel
theorem step11_0 : Good 8 8 disks step11_0F := chunk step11_0C

def step11_1F : List Faces := [[(7,0,1),(7,1,6),(6,1,3),(3,1,2),(6,3,5),(5,3,4)]]
def step11_1P : List Link := [(7,[3,4,5,6,7,0,1,2]),(54,[1,2,3,4,5,6,7,0]),(54,[1,2,3,4,5,6,7,0]),(49,[1,2,3,4,5,6,7,0]),(26,[3,4,5,6,7,0,1,2]),(26,[3,4,5,6,7,0,1,2]),(49,[1,2,3,4,5,6,7,0]),(19,[3,4,5,6,7,0,1,2]),(19,[3,4,5,6,7,0,1,2]),(25,[3,4,5,6,7,0,1,2]),(25,[3,4,5,6,7,0,1,2])]
theorem step11_1C : checkList 8 8 disks (part 8 8 step11_1F) step11_1P=true := by decide +kernel
theorem step11_1 : Good 8 8 disks step11_1F := chunk step11_1C

def step11_2F : List Faces := [[(7,0,1),(7,1,6),(6,1,4),(4,1,2),(4,2,3),(6,4,5)]]
def step11_2P : List Link := [(40,[1,2,3,4,5,6,7,0]),(51,[1,2,3,4,5,6,7,0]),(51,[1,2,3,4,5,6,7,0]),(48,[1,2,3,4,5,6,7,0]),(53,[1,2,3,4,5,6,7,0]),(53,[1,2,3,4,5,6,7,0]),(48,[1,2,3,4,5,6,7,0]),(52,[4,5,6,7,0,1,2,3]),(52,[4,5,6,7,0,1,2,3]),(54,[4,5,6,7,0,1,2,3]),(54,[4,5,6,7,0,1,2,3])]
theorem step11_2C : checkList 8 8 disks (part 8 8 step11_2F) step11_2P=true := by decide +kernel
theorem step11_2 : Good 8 8 disks step11_2F := chunk step11_2C

theorem batch11 : Good 8 8 disks f11 := (combine step11_0 (combine step11_1 step11_2))
#print axioms batch11

end Atlas91.G88
