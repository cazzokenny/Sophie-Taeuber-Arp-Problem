import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step23_0F : List Faces := [[(7,0,4),(4,0,1),(4,1,2),(4,2,3),(7,4,6),(6,4,5)]]
def step23_0P : List Link := [(0,[4,5,6,7,0,1,2,3]),(43,[4,5,6,7,0,1,2,3]),(43,[4,5,6,7,0,1,2,3]),(12,[4,5,6,7,0,1,2,3]),(12,[4,5,6,7,0,1,2,3]),(13,[4,5,6,7,0,1,2,3]),(13,[4,5,6,7,0,1,2,3]),(44,[4,5,6,7,0,1,2,3]),(17,[4,5,6,7,0,1,2,3]),(17,[4,5,6,7,0,1,2,3]),(44,[4,5,6,7,0,1,2,3])]
theorem step23_0C : checkList 8 8 disks (part 8 8 step23_0F) step23_0P=true := by decide +kernel
theorem step23_0 : Good 8 8 disks step23_0F := chunk step23_0C

def step23_1F : List Faces := [[(7,0,4),(4,0,1),(4,1,3),(3,1,2),(7,4,5),(7,5,6)]]
def step23_1P : List Link := [(10,[1,2,3,4,5,6,7,0]),(31,[1,2,3,4,5,6,7,0]),(31,[1,2,3,4,5,6,7,0]),(59,[7,0,1,2,3,4,5,6]),(59,[7,0,1,2,3,4,5,6]),(57,[7,0,1,2,3,4,5,6]),(57,[7,0,1,2,3,4,5,6]),(29,[1,2,3,4,5,6,7,0]),(26,[1,2,3,4,5,6,7,0]),(26,[1,2,3,4,5,6,7,0]),(29,[1,2,3,4,5,6,7,0])]
theorem step23_1C : checkList 8 8 disks (part 8 8 step23_1F) step23_1P=true := by decide +kernel
theorem step23_1 : Good 8 8 disks step23_1F := chunk step23_1C

theorem batch23 : Good 8 8 disks f23 := (combine step23_0 step23_1)
#print axioms batch23

end Atlas91.G88
