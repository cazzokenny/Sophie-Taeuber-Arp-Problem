import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step19_0F : List Faces := [[(7,0,3),(3,0,1),(3,1,2),(7,3,4),(7,4,5),(7,5,6)]]
def step19_0P : List Link := [(39,[3,4,5,6,7,0,1,2]),(47,[3,4,5,6,7,0,1,2]),(47,[3,4,5,6,7,0,1,2]),(46,[3,4,5,6,7,0,1,2]),(46,[3,4,5,6,7,0,1,2]),(47,[7,0,1,2,3,4,5,6]),(47,[7,0,1,2,3,4,5,6]),(50,[3,4,5,6,7,0,1,2]),(46,[7,0,1,2,3,4,5,6]),(46,[7,0,1,2,3,4,5,6]),(50,[3,4,5,6,7,0,1,2])]
theorem step19_0C : checkList 8 8 disks (part 8 8 step19_0F) step19_0P=true := by decide +kernel
theorem step19_0 : Good 8 8 disks step19_0F := chunk step19_0C

def step19_1F : List Faces := [[(7,0,3),(3,0,1),(3,1,2),(7,3,4),(7,4,6),(6,4,5)]]
def step19_1P : List Link := [(38,[3,4,5,6,7,0,1,2]),(47,[3,4,5,6,7,0,1,2]),(47,[3,4,5,6,7,0,1,2]),(45,[3,4,5,6,7,0,1,2]),(45,[3,4,5,6,7,0,1,2]),(27,[4,5,6,7,0,1,2,3]),(27,[4,5,6,7,0,1,2,3]),(20,[4,5,6,7,0,1,2,3]),(28,[4,5,6,7,0,1,2,3]),(28,[4,5,6,7,0,1,2,3]),(20,[4,5,6,7,0,1,2,3])]
theorem step19_1C : checkList 8 8 disks (part 8 8 step19_1F) step19_1P=true := by decide +kernel
theorem step19_1 : Good 8 8 disks step19_1F := chunk step19_1C

def step19_2F : List Faces := [[(7,0,3),(3,0,1),(3,1,2),(7,3,5),(5,3,4),(7,5,6)]]
def step19_2P : List Link := [(37,[3,4,5,6,7,0,1,2]),(44,[3,4,5,6,7,0,1,2]),(46,[3,4,5,6,7,0,1,2]),(46,[3,4,5,6,7,0,1,2]),(44,[3,4,5,6,7,0,1,2]),(34,[3,4,5,6,7,0,1,2]),(34,[3,4,5,6,7,0,1,2]),(49,[3,4,5,6,7,0,1,2]),(60,[3,4,5,6,7,0,1,2]),(60,[3,4,5,6,7,0,1,2]),(49,[3,4,5,6,7,0,1,2])]
theorem step19_2C : checkList 8 8 disks (part 8 8 step19_2F) step19_2P=true := by decide +kernel
theorem step19_2 : Good 8 8 disks step19_2F := chunk step19_2C

theorem batch19 : Good 8 8 disks f19 := (combine step19_0 (combine step19_1 step19_2))
#print axioms batch19

end Atlas91.G88
