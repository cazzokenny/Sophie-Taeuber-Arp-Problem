import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step34_0F : List Faces := [[(7,0,6),(6,0,1),(6,1,4),(4,1,2),(4,2,3),(6,4,5)]]
def step34_0P : List Link := [(7,[6,7,0,1,2,3,4,5]),(25,[6,7,0,1,2,3,4,5]),(25,[6,7,0,1,2,3,4,5]),(26,[6,7,0,1,2,3,4,5]),(19,[6,7,0,1,2,3,4,5]),(19,[6,7,0,1,2,3,4,5]),(26,[6,7,0,1,2,3,4,5]),(49,[4,5,6,7,0,1,2,3]),(49,[4,5,6,7,0,1,2,3]),(54,[4,5,6,7,0,1,2,3]),(54,[4,5,6,7,0,1,2,3])]
theorem step34_0C : checkList 8 8 disks (part 8 8 step34_0F) step34_0P=true := by decide +kernel
theorem step34_0 : Good 8 8 disks step34_0F := chunk step34_0C

def step34_1F : List Faces := [[(7,0,6),(6,0,1),(6,1,4),(4,1,3),(3,1,2),(6,4,5)]]
def step34_1P : List Link := [(6,[1,2,3,4,5,6,7,0]),(25,[6,7,0,1,2,3,4,5]),(25,[6,7,0,1,2,3,4,5]),(18,[1,2,3,4,5,6,7,0]),(23,[6,7,0,1,2,3,4,5]),(23,[6,7,0,1,2,3,4,5]),(18,[1,2,3,4,5,6,7,0]),(24,[1,2,3,4,5,6,7,0]),(24,[1,2,3,4,5,6,7,0]),(22,[1,2,3,4,5,6,7,0]),(22,[1,2,3,4,5,6,7,0])]
theorem step34_1C : checkList 8 8 disks (part 8 8 step34_1F) step34_1P=true := by decide +kernel
theorem step34_1 : Good 8 8 disks step34_1F := chunk step34_1C

def step34_2F : List Faces := [[(7,0,6),(6,0,1),(6,1,5),(5,1,2),(5,2,3),(5,3,4)]]
def step34_2P : List Link := [(38,[5,6,7,0,1,2,3,4]),(27,[6,7,0,1,2,3,4,5]),(27,[6,7,0,1,2,3,4,5]),(28,[6,7,0,1,2,3,4,5]),(28,[6,7,0,1,2,3,4,5]),(20,[6,7,0,1,2,3,4,5]),(20,[6,7,0,1,2,3,4,5]),(45,[5,6,7,0,1,2,3,4]),(45,[5,6,7,0,1,2,3,4]),(47,[5,6,7,0,1,2,3,4]),(47,[5,6,7,0,1,2,3,4])]
theorem step34_2C : checkList 8 8 disks (part 8 8 step34_2F) step34_2P=true := by decide +kernel
theorem step34_2 : Good 8 8 disks step34_2F := chunk step34_2C

theorem batch34 : Good 8 8 disks f34 := (combine step34_0 (combine step34_1 step34_2))
#print axioms batch34

end Atlas91.G88
