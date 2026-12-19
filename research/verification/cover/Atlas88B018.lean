import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step18_0F : List Faces := [[(7,0,2),(2,0,1),(7,2,6),(6,2,5),(5,2,3),(5,3,4)]]
def step18_0P : List Link := [(36,[2,3,4,5,6,7,0,1]),(43,[2,3,4,5,6,7,0,1]),(43,[2,3,4,5,6,7,0,1]),(45,[2,3,4,5,6,7,0,1]),(45,[2,3,4,5,6,7,0,1]),(48,[2,3,4,5,6,7,0,1]),(48,[2,3,4,5,6,7,0,1]),(58,[5,6,7,0,1,2,3,4]),(59,[5,6,7,0,1,2,3,4]),(59,[5,6,7,0,1,2,3,4]),(58,[5,6,7,0,1,2,3,4])]
theorem step18_0C : checkList 8 8 disks (part 8 8 step18_0F) step18_0P=true := by decide +kernel
theorem step18_0 : Good 8 8 disks step18_0F := chunk step18_0C

def step18_1F : List Faces := [[(7,0,2),(2,0,1),(7,2,6),(6,2,5),(5,2,4),(4,2,3)]]
def step18_1P : List Link := [(0,[2,3,4,5,6,7,0,1]),(43,[2,3,4,5,6,7,0,1]),(43,[2,3,4,5,6,7,0,1]),(44,[2,3,4,5,6,7,0,1]),(44,[2,3,4,5,6,7,0,1]),(17,[2,3,4,5,6,7,0,1]),(17,[2,3,4,5,6,7,0,1]),(13,[2,3,4,5,6,7,0,1]),(12,[2,3,4,5,6,7,0,1]),(12,[2,3,4,5,6,7,0,1]),(13,[2,3,4,5,6,7,0,1])]
theorem step18_1C : checkList 8 8 disks (part 8 8 step18_1F) step18_1P=true := by decide +kernel
theorem step18_1 : Good 8 8 disks step18_1F := chunk step18_1C

theorem batch18 : Good 8 8 disks f18 := (combine step18_0 step18_1)
#print axioms batch18

end Atlas91.G88
