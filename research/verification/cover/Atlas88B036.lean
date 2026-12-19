import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step36_0F : List Faces := [[(7,0,6),(6,0,1),(6,1,5),(5,1,4),(4,1,3),(3,1,2)]]
def step36_0P : List Link := [(1,[1,2,3,4,5,6,7,0]),(31,[6,7,0,1,2,3,4,5]),(31,[6,7,0,1,2,3,4,5]),(30,[6,7,0,1,2,3,4,5]),(30,[6,7,0,1,2,3,4,5]),(18,[1,2,3,4,5,6,7,0]),(18,[1,2,3,4,5,6,7,0]),(14,[1,2,3,4,5,6,7,0]),(14,[1,2,3,4,5,6,7,0]),(12,[1,2,3,4,5,6,7,0]),(12,[1,2,3,4,5,6,7,0])]
theorem step36_0C : checkList 8 8 disks (part 8 8 step36_0F) step36_0P=true := by decide +kernel
theorem step36_0 : Good 8 8 disks step36_0F := chunk step36_0C

def step36_1F : List Faces := [[(7,0,6),(6,0,2),(2,0,1),(6,2,3),(6,3,4),(6,4,5)]]
def step36_1P : List Link := [(37,[6,7,0,1,2,3,4,5]),(34,[6,7,0,1,2,3,4,5]),(34,[6,7,0,1,2,3,4,5]),(60,[6,7,0,1,2,3,4,5]),(60,[6,7,0,1,2,3,4,5]),(49,[6,7,0,1,2,3,4,5]),(44,[6,7,0,1,2,3,4,5]),(44,[6,7,0,1,2,3,4,5]),(49,[6,7,0,1,2,3,4,5]),(46,[6,7,0,1,2,3,4,5]),(46,[6,7,0,1,2,3,4,5])]
theorem step36_1C : checkList 8 8 disks (part 8 8 step36_1F) step36_1P=true := by decide +kernel
theorem step36_1 : Good 8 8 disks step36_1F := chunk step36_1C

def step36_2F : List Faces := [[(7,0,6),(6,0,2),(2,0,1),(6,2,3),(6,3,5),(5,3,4)]]
def step36_2P : List Link := [(9,[3,4,5,6,7,0,1,2]),(34,[6,7,0,1,2,3,4,5]),(34,[6,7,0,1,2,3,4,5]),(33,[3,4,5,6,7,0,1,2]),(33,[3,4,5,6,7,0,1,2]),(24,[3,4,5,6,7,0,1,2]),(30,[3,4,5,6,7,0,1,2]),(30,[3,4,5,6,7,0,1,2]),(24,[3,4,5,6,7,0,1,2]),(28,[3,4,5,6,7,0,1,2]),(28,[3,4,5,6,7,0,1,2])]
theorem step36_2C : checkList 8 8 disks (part 8 8 step36_2F) step36_2P=true := by decide +kernel
theorem step36_2 : Good 8 8 disks step36_2F := chunk step36_2C

theorem batch36 : Good 8 8 disks f36 := (combine step36_0 (combine step36_1 step36_2))
#print axioms batch36

end Atlas91.G88
