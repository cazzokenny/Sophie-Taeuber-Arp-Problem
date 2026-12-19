import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step16_0F : List Faces := [[(7,0,2),(2,0,1),(7,2,4),(4,2,3),(7,4,6),(6,4,5)]]
def step16_0P : List Link := [(7,[4,5,6,7,0,1,2,3]),(54,[2,3,4,5,6,7,0,1]),(54,[2,3,4,5,6,7,0,1]),(49,[2,3,4,5,6,7,0,1]),(26,[4,5,6,7,0,1,2,3]),(26,[4,5,6,7,0,1,2,3]),(49,[2,3,4,5,6,7,0,1]),(19,[4,5,6,7,0,1,2,3]),(25,[4,5,6,7,0,1,2,3]),(25,[4,5,6,7,0,1,2,3]),(19,[4,5,6,7,0,1,2,3])]
theorem step16_0C : checkList 8 8 disks (part 8 8 step16_0F) step16_0P=true := by decide +kernel
theorem step16_0 : Good 8 8 disks step16_0F := chunk step16_0C

def step16_1F : List Faces := [[(7,0,2),(2,0,1),(7,2,5),(5,2,3),(5,3,4),(7,5,6)]]
def step16_1P : List Link := [(40,[2,3,4,5,6,7,0,1]),(51,[2,3,4,5,6,7,0,1]),(51,[2,3,4,5,6,7,0,1]),(48,[2,3,4,5,6,7,0,1]),(53,[2,3,4,5,6,7,0,1]),(53,[2,3,4,5,6,7,0,1]),(48,[2,3,4,5,6,7,0,1]),(52,[5,6,7,0,1,2,3,4]),(54,[5,6,7,0,1,2,3,4]),(54,[5,6,7,0,1,2,3,4]),(52,[5,6,7,0,1,2,3,4])]
theorem step16_1C : checkList 8 8 disks (part 8 8 step16_1F) step16_1P=true := by decide +kernel
theorem step16_1 : Good 8 8 disks step16_1F := chunk step16_1C

def step16_2F : List Faces := [[(7,0,2),(2,0,1),(7,2,5),(5,2,4),(4,2,3),(7,5,6)]]
def step16_2P : List Link := [(5,[2,3,4,5,6,7,0,1]),(51,[2,3,4,5,6,7,0,1]),(51,[2,3,4,5,6,7,0,1]),(17,[2,3,4,5,6,7,0,1]),(52,[2,3,4,5,6,7,0,1]),(52,[2,3,4,5,6,7,0,1]),(17,[2,3,4,5,6,7,0,1]),(23,[2,3,4,5,6,7,0,1]),(22,[2,3,4,5,6,7,0,1]),(22,[2,3,4,5,6,7,0,1]),(23,[2,3,4,5,6,7,0,1])]
theorem step16_2C : checkList 8 8 disks (part 8 8 step16_2F) step16_2P=true := by decide +kernel
theorem step16_2 : Good 8 8 disks step16_2F := chunk step16_2C

theorem batch16 : Good 8 8 disks f16 := (combine step16_0 (combine step16_1 step16_2))
#print axioms batch16

end Atlas91.G88
