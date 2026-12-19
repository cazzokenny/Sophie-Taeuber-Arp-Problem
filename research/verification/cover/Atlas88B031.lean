import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step31_0F : List Faces := [[(7,0,5),(5,0,4),(4,0,3),(3,0,2),(2,0,1),(7,5,6)]]
def step31_0P : List Link := [(1,[0,1,2,3,4,5,6,7]),(31,[5,6,7,0,1,2,3,4]),(31,[5,6,7,0,1,2,3,4]),(30,[5,6,7,0,1,2,3,4]),(30,[5,6,7,0,1,2,3,4]),(18,[0,1,2,3,4,5,6,7]),(18,[0,1,2,3,4,5,6,7]),(12,[0,1,2,3,4,5,6,7]),(14,[0,1,2,3,4,5,6,7]),(14,[0,1,2,3,4,5,6,7]),(12,[0,1,2,3,4,5,6,7])]
theorem step31_0C : checkList 8 8 disks (part 8 8 step31_0F) step31_0P=true := by decide +kernel
theorem step31_0 : Good 8 8 disks step31_0F := chunk step31_0C

def step31_1F : List Faces := [[(7,0,6),(6,0,1),(6,1,2),(6,2,3),(6,3,4),(6,4,5)]]
def step31_1P : List Link := [(0,[6,7,0,1,2,3,4,5]),(12,[6,7,0,1,2,3,4,5]),(12,[6,7,0,1,2,3,4,5]),(13,[6,7,0,1,2,3,4,5]),(13,[6,7,0,1,2,3,4,5]),(17,[6,7,0,1,2,3,4,5]),(17,[6,7,0,1,2,3,4,5]),(44,[6,7,0,1,2,3,4,5]),(44,[6,7,0,1,2,3,4,5]),(43,[6,7,0,1,2,3,4,5]),(43,[6,7,0,1,2,3,4,5])]
theorem step31_1C : checkList 8 8 disks (part 8 8 step31_1F) step31_1P=true := by decide +kernel
theorem step31_1 : Good 8 8 disks step31_1F := chunk step31_1C

theorem batch31 : Good 8 8 disks f31 := (combine step31_0 step31_1)
#print axioms batch31

end Atlas91.G88
