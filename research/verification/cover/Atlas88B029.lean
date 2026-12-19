import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step29_0F : List Faces := [[(7,0,5),(5,0,3),(3,0,1),(3,1,2),(5,3,4),(7,5,6)]]
def step29_0P : List Link := [(7,[5,6,7,0,1,2,3,4]),(25,[5,6,7,0,1,2,3,4]),(25,[5,6,7,0,1,2,3,4]),(26,[5,6,7,0,1,2,3,4]),(19,[5,6,7,0,1,2,3,4]),(19,[5,6,7,0,1,2,3,4]),(26,[5,6,7,0,1,2,3,4]),(54,[3,4,5,6,7,0,1,2]),(49,[3,4,5,6,7,0,1,2]),(49,[3,4,5,6,7,0,1,2]),(54,[3,4,5,6,7,0,1,2])]
theorem step29_0C : checkList 8 8 disks (part 8 8 step29_0F) step29_0P=true := by decide +kernel
theorem step29_0 : Good 8 8 disks step29_0F := chunk step29_0C

def step29_1F : List Faces := [[(7,0,5),(5,0,3),(3,0,2),(2,0,1),(5,3,4),(7,5,6)]]
def step29_1P : List Link := [(6,[0,1,2,3,4,5,6,7]),(25,[5,6,7,0,1,2,3,4]),(25,[5,6,7,0,1,2,3,4]),(18,[0,1,2,3,4,5,6,7]),(23,[5,6,7,0,1,2,3,4]),(23,[5,6,7,0,1,2,3,4]),(18,[0,1,2,3,4,5,6,7]),(22,[0,1,2,3,4,5,6,7]),(24,[0,1,2,3,4,5,6,7]),(24,[0,1,2,3,4,5,6,7]),(22,[0,1,2,3,4,5,6,7])]
theorem step29_1C : checkList 8 8 disks (part 8 8 step29_1F) step29_1P=true := by decide +kernel
theorem step29_1 : Good 8 8 disks step29_1F := chunk step29_1C

def step29_2F : List Faces := [[(7,0,5),(5,0,4),(4,0,1),(4,1,2),(4,2,3),(7,5,6)]]
def step29_2P : List Link := [(38,[4,5,6,7,0,1,2,3]),(27,[5,6,7,0,1,2,3,4]),(27,[5,6,7,0,1,2,3,4]),(28,[5,6,7,0,1,2,3,4]),(28,[5,6,7,0,1,2,3,4]),(20,[5,6,7,0,1,2,3,4]),(20,[5,6,7,0,1,2,3,4]),(47,[4,5,6,7,0,1,2,3]),(45,[4,5,6,7,0,1,2,3]),(45,[4,5,6,7,0,1,2,3]),(47,[4,5,6,7,0,1,2,3])]
theorem step29_2C : checkList 8 8 disks (part 8 8 step29_2F) step29_2P=true := by decide +kernel
theorem step29_2 : Good 8 8 disks step29_2F := chunk step29_2C

theorem batch29 : Good 8 8 disks f29 := (combine step29_0 (combine step29_1 step29_2))
#print axioms batch29

end Atlas91.G88
