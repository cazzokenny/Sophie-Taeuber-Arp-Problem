import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step2_0F : List Faces := [[(7,0,1),(7,1,2),(7,2,4),(4,2,3),(7,4,6),(6,4,5)]]
def step2_0P : List Link := [(6,[7,0,1,2,3,4,5,6]),(22,[7,0,1,2,3,4,5,6]),(22,[7,0,1,2,3,4,5,6]),(24,[7,0,1,2,3,4,5,6]),(18,[7,0,1,2,3,4,5,6]),(18,[7,0,1,2,3,4,5,6]),(24,[7,0,1,2,3,4,5,6]),(23,[4,5,6,7,0,1,2,3]),(23,[4,5,6,7,0,1,2,3]),(25,[4,5,6,7,0,1,2,3]),(25,[4,5,6,7,0,1,2,3])]
theorem step2_0C : checkList 8 8 disks (part 8 8 step2_0F) step2_0P=true := by decide +kernel
theorem step2_0 : Good 8 8 disks step2_0F := chunk step2_0C

def step2_1F : List Faces := [[(7,0,1),(7,1,2),(7,2,5),(5,2,3),(5,3,4),(7,5,6)]]
def step2_1P : List Link := [(7,[7,0,1,2,3,4,5,6]),(25,[7,0,1,2,3,4,5,6]),(25,[7,0,1,2,3,4,5,6]),(26,[7,0,1,2,3,4,5,6]),(19,[7,0,1,2,3,4,5,6]),(19,[7,0,1,2,3,4,5,6]),(26,[7,0,1,2,3,4,5,6]),(49,[5,6,7,0,1,2,3,4]),(49,[5,6,7,0,1,2,3,4]),(54,[5,6,7,0,1,2,3,4]),(54,[5,6,7,0,1,2,3,4])]
theorem step2_1C : checkList 8 8 disks (part 8 8 step2_1F) step2_1P=true := by decide +kernel
theorem step2_1 : Good 8 8 disks step2_1F := chunk step2_1C

def step2_2F : List Faces := [[(7,0,1),(7,1,2),(7,2,5),(5,2,4),(4,2,3),(7,5,6)]]
def step2_2P : List Link := [(6,[2,3,4,5,6,7,0,1]),(25,[7,0,1,2,3,4,5,6]),(25,[7,0,1,2,3,4,5,6]),(18,[2,3,4,5,6,7,0,1]),(23,[7,0,1,2,3,4,5,6]),(23,[7,0,1,2,3,4,5,6]),(18,[2,3,4,5,6,7,0,1]),(24,[2,3,4,5,6,7,0,1]),(24,[2,3,4,5,6,7,0,1]),(22,[2,3,4,5,6,7,0,1]),(22,[2,3,4,5,6,7,0,1])]
theorem step2_2C : checkList 8 8 disks (part 8 8 step2_2F) step2_2P=true := by decide +kernel
theorem step2_2 : Good 8 8 disks step2_2F := chunk step2_2C

theorem batch2 : Good 8 8 disks f2 := (combine step2_0 (combine step2_1 step2_2))
#print axioms batch2

end Atlas91.G88
