import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step17_0F : List Faces := [[(7,0,2),(2,0,1),(7,2,6),(6,2,3),(6,3,4),(6,4,5)]]
def step17_0P : List Link := [(39,[2,3,4,5,6,7,0,1]),(47,[2,3,4,5,6,7,0,1]),(47,[2,3,4,5,6,7,0,1]),(46,[2,3,4,5,6,7,0,1]),(46,[2,3,4,5,6,7,0,1]),(50,[2,3,4,5,6,7,0,1]),(50,[2,3,4,5,6,7,0,1]),(46,[6,7,0,1,2,3,4,5]),(47,[6,7,0,1,2,3,4,5]),(47,[6,7,0,1,2,3,4,5]),(46,[6,7,0,1,2,3,4,5])]
theorem step17_0C : checkList 8 8 disks (part 8 8 step17_0F) step17_0P=true := by decide +kernel
theorem step17_0 : Good 8 8 disks step17_0F := chunk step17_0C

def step17_1F : List Faces := [[(7,0,2),(2,0,1),(7,2,6),(6,2,3),(6,3,5),(5,3,4)]]
def step17_1P : List Link := [(38,[2,3,4,5,6,7,0,1]),(47,[2,3,4,5,6,7,0,1]),(47,[2,3,4,5,6,7,0,1]),(45,[2,3,4,5,6,7,0,1]),(45,[2,3,4,5,6,7,0,1]),(20,[3,4,5,6,7,0,1,2]),(20,[3,4,5,6,7,0,1,2]),(28,[3,4,5,6,7,0,1,2]),(27,[3,4,5,6,7,0,1,2]),(27,[3,4,5,6,7,0,1,2]),(28,[3,4,5,6,7,0,1,2])]
theorem step17_1C : checkList 8 8 disks (part 8 8 step17_1F) step17_1P=true := by decide +kernel
theorem step17_1 : Good 8 8 disks step17_1F := chunk step17_1C

def step17_2F : List Faces := [[(7,0,2),(2,0,1),(7,2,6),(6,2,4),(4,2,3),(6,4,5)]]
def step17_2P : List Link := [(37,[2,3,4,5,6,7,0,1]),(44,[2,3,4,5,6,7,0,1]),(46,[2,3,4,5,6,7,0,1]),(46,[2,3,4,5,6,7,0,1]),(44,[2,3,4,5,6,7,0,1]),(49,[2,3,4,5,6,7,0,1]),(49,[2,3,4,5,6,7,0,1]),(60,[2,3,4,5,6,7,0,1]),(34,[2,3,4,5,6,7,0,1]),(34,[2,3,4,5,6,7,0,1]),(60,[2,3,4,5,6,7,0,1])]
theorem step17_2C : checkList 8 8 disks (part 8 8 step17_2F) step17_2P=true := by decide +kernel
theorem step17_2 : Good 8 8 disks step17_2F := chunk step17_2C

theorem batch17 : Good 8 8 disks f17 := (combine step17_0 (combine step17_1 step17_2))
#print axioms batch17

end Atlas91.G88
