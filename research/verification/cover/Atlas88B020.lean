import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step20_0F : List Faces := [[(7,0,3),(3,0,1),(3,1,2),(7,3,6),(6,3,4),(6,4,5)]]
def step20_0P : List Link := [(36,[3,4,5,6,7,0,1,2]),(43,[3,4,5,6,7,0,1,2]),(43,[3,4,5,6,7,0,1,2]),(45,[3,4,5,6,7,0,1,2]),(45,[3,4,5,6,7,0,1,2]),(59,[6,7,0,1,2,3,4,5]),(59,[6,7,0,1,2,3,4,5]),(48,[3,4,5,6,7,0,1,2]),(58,[6,7,0,1,2,3,4,5]),(58,[6,7,0,1,2,3,4,5]),(48,[3,4,5,6,7,0,1,2])]
theorem step20_0C : checkList 8 8 disks (part 8 8 step20_0F) step20_0P=true := by decide +kernel
theorem step20_0 : Good 8 8 disks step20_0F := chunk step20_0C

def step20_1F : List Faces := [[(7,0,3),(3,0,1),(3,1,2),(7,3,6),(6,3,5),(5,3,4)]]
def step20_1P : List Link := [(0,[3,4,5,6,7,0,1,2]),(43,[3,4,5,6,7,0,1,2]),(43,[3,4,5,6,7,0,1,2]),(44,[3,4,5,6,7,0,1,2]),(44,[3,4,5,6,7,0,1,2]),(12,[3,4,5,6,7,0,1,2]),(12,[3,4,5,6,7,0,1,2]),(17,[3,4,5,6,7,0,1,2]),(13,[3,4,5,6,7,0,1,2]),(13,[3,4,5,6,7,0,1,2]),(17,[3,4,5,6,7,0,1,2])]
theorem step20_1C : checkList 8 8 disks (part 8 8 step20_1F) step20_1P=true := by decide +kernel
theorem step20_1 : Good 8 8 disks step20_1F := chunk step20_1C

theorem batch20 : Good 8 8 disks f20 := (combine step20_0 step20_1)
#print axioms batch20

end Atlas91.G88
