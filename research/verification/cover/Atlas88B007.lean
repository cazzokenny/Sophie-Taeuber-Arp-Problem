import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step7_0F : List Faces := [[(7,0,1),(7,1,4),(4,1,3),(3,1,2),(7,4,5),(7,5,6)]]
def step7_0P : List Link := [(7,[1,2,3,4,5,6,7,0]),(25,[1,2,3,4,5,6,7,0]),(25,[1,2,3,4,5,6,7,0]),(54,[7,0,1,2,3,4,5,6]),(54,[7,0,1,2,3,4,5,6]),(19,[1,2,3,4,5,6,7,0]),(49,[7,0,1,2,3,4,5,6]),(49,[7,0,1,2,3,4,5,6]),(19,[1,2,3,4,5,6,7,0]),(26,[1,2,3,4,5,6,7,0]),(26,[1,2,3,4,5,6,7,0])]
theorem step7_0C : checkList 8 8 disks (part 8 8 step7_0F) step7_0P=true := by decide +kernel
theorem step7_0 : Good 8 8 disks step7_0F := chunk step7_0C

def step7_1F : List Faces := [[(7,0,1),(7,1,4),(4,1,3),(3,1,2),(7,4,6),(6,4,5)]]
def step7_1P : List Link := [(6,[4,5,6,7,0,1,2,3]),(25,[1,2,3,4,5,6,7,0]),(25,[1,2,3,4,5,6,7,0]),(22,[4,5,6,7,0,1,2,3]),(22,[4,5,6,7,0,1,2,3]),(23,[1,2,3,4,5,6,7,0]),(24,[4,5,6,7,0,1,2,3]),(24,[4,5,6,7,0,1,2,3]),(23,[1,2,3,4,5,6,7,0]),(18,[4,5,6,7,0,1,2,3]),(18,[4,5,6,7,0,1,2,3])]
theorem step7_1C : checkList 8 8 disks (part 8 8 step7_1F) step7_1P=true := by decide +kernel
theorem step7_1 : Good 8 8 disks step7_1F := chunk step7_1C

def step7_2F : List Faces := [[(7,0,1),(7,1,5),(5,1,2),(5,2,3),(5,3,4),(7,5,6)]]
def step7_2P : List Link := [(37,[5,6,7,0,1,2,3,4]),(34,[5,6,7,0,1,2,3,4]),(34,[5,6,7,0,1,2,3,4]),(60,[5,6,7,0,1,2,3,4]),(60,[5,6,7,0,1,2,3,4]),(46,[5,6,7,0,1,2,3,4]),(49,[5,6,7,0,1,2,3,4]),(49,[5,6,7,0,1,2,3,4]),(46,[5,6,7,0,1,2,3,4]),(44,[5,6,7,0,1,2,3,4]),(44,[5,6,7,0,1,2,3,4])]
theorem step7_2C : checkList 8 8 disks (part 8 8 step7_2F) step7_2P=true := by decide +kernel
theorem step7_2 : Good 8 8 disks step7_2F := chunk step7_2C

theorem batch7 : Good 8 8 disks f7 := (combine step7_0 (combine step7_1 step7_2))
#print axioms batch7

end Atlas91.G88
