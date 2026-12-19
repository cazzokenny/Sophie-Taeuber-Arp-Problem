import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step39_0F : List Faces := [[(7,0,6),(6,0,3),(3,0,2),(2,0,1),(6,3,5),(5,3,4)]]
def step39_0P : List Link := [(6,[3,4,5,6,7,0,1,2]),(25,[0,1,2,3,4,5,6,7]),(25,[0,1,2,3,4,5,6,7]),(22,[3,4,5,6,7,0,1,2]),(22,[3,4,5,6,7,0,1,2]),(23,[0,1,2,3,4,5,6,7]),(24,[3,4,5,6,7,0,1,2]),(24,[3,4,5,6,7,0,1,2]),(23,[0,1,2,3,4,5,6,7]),(18,[3,4,5,6,7,0,1,2]),(18,[3,4,5,6,7,0,1,2])]
theorem step39_0C : checkList 8 8 disks (part 8 8 step39_0F) step39_0P=true := by decide +kernel
theorem step39_0 : Good 8 8 disks step39_0F := chunk step39_0C

def step39_1F : List Faces := [[(7,0,6),(6,0,4),(4,0,1),(4,1,2),(4,2,3),(6,4,5)]]
def step39_1P : List Link := [(37,[4,5,6,7,0,1,2,3]),(34,[4,5,6,7,0,1,2,3]),(34,[4,5,6,7,0,1,2,3]),(60,[4,5,6,7,0,1,2,3]),(60,[4,5,6,7,0,1,2,3]),(46,[4,5,6,7,0,1,2,3]),(49,[4,5,6,7,0,1,2,3]),(49,[4,5,6,7,0,1,2,3]),(46,[4,5,6,7,0,1,2,3]),(44,[4,5,6,7,0,1,2,3]),(44,[4,5,6,7,0,1,2,3])]
theorem step39_1C : checkList 8 8 disks (part 8 8 step39_1F) step39_1P=true := by decide +kernel
theorem step39_1 : Good 8 8 disks step39_1F := chunk step39_1C

def step39_2F : List Faces := [[(7,0,6),(6,0,4),(4,0,1),(4,1,3),(3,1,2),(6,4,5)]]
def step39_2P : List Link := [(9,[1,2,3,4,5,6,7,0]),(34,[4,5,6,7,0,1,2,3]),(34,[4,5,6,7,0,1,2,3]),(33,[1,2,3,4,5,6,7,0]),(33,[1,2,3,4,5,6,7,0]),(28,[1,2,3,4,5,6,7,0]),(24,[1,2,3,4,5,6,7,0]),(24,[1,2,3,4,5,6,7,0]),(28,[1,2,3,4,5,6,7,0]),(30,[1,2,3,4,5,6,7,0]),(30,[1,2,3,4,5,6,7,0])]
theorem step39_2C : checkList 8 8 disks (part 8 8 step39_2F) step39_2P=true := by decide +kernel
theorem step39_2 : Good 8 8 disks step39_2F := chunk step39_2C

theorem batch39 : Good 8 8 disks f39 := (combine step39_0 (combine step39_1 step39_2))
#print axioms batch39

end Atlas91.G88
