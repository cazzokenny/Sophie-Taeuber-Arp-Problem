import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step44_0F : List Faces := [[(7,0,6),(6,0,5),(5,0,4),(4,0,1),(4,1,2),(4,2,3)]]
def step44_0P : List Link := [(39,[0,1,2,3,4,5,6,7]),(47,[0,1,2,3,4,5,6,7]),(47,[0,1,2,3,4,5,6,7]),(46,[0,1,2,3,4,5,6,7]),(46,[0,1,2,3,4,5,6,7]),(50,[0,1,2,3,4,5,6,7]),(50,[0,1,2,3,4,5,6,7]),(46,[4,5,6,7,0,1,2,3]),(46,[4,5,6,7,0,1,2,3]),(47,[4,5,6,7,0,1,2,3]),(47,[4,5,6,7,0,1,2,3])]
theorem step44_0C : checkList 8 8 disks (part 8 8 step44_0F) step44_0P=true := by decide +kernel
theorem step44_0 : Good 8 8 disks step44_0F := chunk step44_0C

def step44_1F : List Faces := [[(7,0,6),(6,0,5),(5,0,4),(4,0,1),(4,1,3),(3,1,2)]]
def step44_1P : List Link := [(38,[0,1,2,3,4,5,6,7]),(47,[0,1,2,3,4,5,6,7]),(47,[0,1,2,3,4,5,6,7]),(45,[0,1,2,3,4,5,6,7]),(45,[0,1,2,3,4,5,6,7]),(20,[1,2,3,4,5,6,7,0]),(20,[1,2,3,4,5,6,7,0]),(28,[1,2,3,4,5,6,7,0]),(28,[1,2,3,4,5,6,7,0]),(27,[1,2,3,4,5,6,7,0]),(27,[1,2,3,4,5,6,7,0])]
theorem step44_1C : checkList 8 8 disks (part 8 8 step44_1F) step44_1P=true := by decide +kernel
theorem step44_1 : Good 8 8 disks step44_1F := chunk step44_1C

def step44_2F : List Faces := [[(7,0,6),(6,0,5),(5,0,4),(4,0,2),(2,0,1),(4,2,3)]]
def step44_2P : List Link := [(37,[0,1,2,3,4,5,6,7]),(44,[0,1,2,3,4,5,6,7]),(46,[0,1,2,3,4,5,6,7]),(46,[0,1,2,3,4,5,6,7]),(44,[0,1,2,3,4,5,6,7]),(49,[0,1,2,3,4,5,6,7]),(49,[0,1,2,3,4,5,6,7]),(60,[0,1,2,3,4,5,6,7]),(60,[0,1,2,3,4,5,6,7]),(34,[0,1,2,3,4,5,6,7]),(34,[0,1,2,3,4,5,6,7])]
theorem step44_2C : checkList 8 8 disks (part 8 8 step44_2F) step44_2P=true := by decide +kernel
theorem step44_2 : Good 8 8 disks step44_2F := chunk step44_2C

theorem batch44 : Good 8 8 disks f44 := (combine step44_0 (combine step44_1 step44_2))
#print axioms batch44

end Atlas91.G88
