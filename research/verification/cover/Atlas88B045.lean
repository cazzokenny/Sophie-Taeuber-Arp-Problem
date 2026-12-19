import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step45_0F : List Faces := [[(7,0,6),(6,0,5),(5,0,4),(4,0,3),(3,0,1),(3,1,2)]]
def step45_0P : List Link := [(36,[0,1,2,3,4,5,6,7]),(43,[0,1,2,3,4,5,6,7]),(43,[0,1,2,3,4,5,6,7]),(45,[0,1,2,3,4,5,6,7]),(45,[0,1,2,3,4,5,6,7]),(48,[0,1,2,3,4,5,6,7]),(48,[0,1,2,3,4,5,6,7]),(58,[3,4,5,6,7,0,1,2]),(58,[3,4,5,6,7,0,1,2]),(59,[3,4,5,6,7,0,1,2]),(59,[3,4,5,6,7,0,1,2])]
theorem step45_0C : checkList 8 8 disks (part 8 8 step45_0F) step45_0P=true := by decide +kernel
theorem step45_0 : Good 8 8 disks step45_0F := chunk step45_0C

def step45_1F : List Faces := [[(7,0,6),(6,0,5),(5,0,4),(4,0,3),(3,0,2),(2,0,1)]]
def step45_1P : List Link := [(0,[0,1,2,3,4,5,6,7]),(43,[0,1,2,3,4,5,6,7]),(43,[0,1,2,3,4,5,6,7]),(44,[0,1,2,3,4,5,6,7]),(44,[0,1,2,3,4,5,6,7]),(17,[0,1,2,3,4,5,6,7]),(17,[0,1,2,3,4,5,6,7]),(13,[0,1,2,3,4,5,6,7]),(13,[0,1,2,3,4,5,6,7]),(12,[0,1,2,3,4,5,6,7]),(12,[0,1,2,3,4,5,6,7])]
theorem step45_1C : checkList 8 8 disks (part 8 8 step45_1F) step45_1P=true := by decide +kernel
theorem step45_1 : Good 8 8 disks step45_1F := chunk step45_1C

theorem batch45 : Good 8 8 disks f45 := (combine step45_0 step45_1)
#print axioms batch45

end Atlas91.G88
