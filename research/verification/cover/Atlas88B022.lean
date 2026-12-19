import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step22_0F : List Faces := [[(7,0,3),(3,0,2),(2,0,1),(7,3,6),(6,3,4),(6,4,5)]]
def step22_0P : List Link := [(10,[0,1,2,3,4,5,6,7]),(31,[0,1,2,3,4,5,6,7]),(31,[0,1,2,3,4,5,6,7]),(29,[0,1,2,3,4,5,6,7]),(29,[0,1,2,3,4,5,6,7]),(59,[6,7,0,1,2,3,4,5]),(59,[6,7,0,1,2,3,4,5]),(26,[0,1,2,3,4,5,6,7]),(57,[6,7,0,1,2,3,4,5]),(57,[6,7,0,1,2,3,4,5]),(26,[0,1,2,3,4,5,6,7])]
theorem step22_0C : checkList 8 8 disks (part 8 8 step22_0F) step22_0P=true := by decide +kernel
theorem step22_0 : Good 8 8 disks step22_0F := chunk step22_0C

def step22_1F : List Faces := [[(7,0,3),(3,0,2),(2,0,1),(7,3,6),(6,3,5),(5,3,4)]]
def step22_1P : List Link := [(1,[3,4,5,6,7,0,1,2]),(31,[0,1,2,3,4,5,6,7]),(31,[0,1,2,3,4,5,6,7]),(30,[0,1,2,3,4,5,6,7]),(30,[0,1,2,3,4,5,6,7]),(12,[3,4,5,6,7,0,1,2]),(12,[3,4,5,6,7,0,1,2]),(18,[3,4,5,6,7,0,1,2]),(14,[3,4,5,6,7,0,1,2]),(14,[3,4,5,6,7,0,1,2]),(18,[3,4,5,6,7,0,1,2])]
theorem step22_1C : checkList 8 8 disks (part 8 8 step22_1F) step22_1P=true := by decide +kernel
theorem step22_1 : Good 8 8 disks step22_1F := chunk step22_1C

def step22_2F : List Faces := [[(7,0,4),(4,0,1),(4,1,2),(4,2,3),(7,4,5),(7,5,6)]]
def step22_2P : List Link := [(36,[4,5,6,7,0,1,2,3]),(43,[4,5,6,7,0,1,2,3]),(43,[4,5,6,7,0,1,2,3]),(59,[7,0,1,2,3,4,5,6]),(59,[7,0,1,2,3,4,5,6]),(58,[7,0,1,2,3,4,5,6]),(58,[7,0,1,2,3,4,5,6]),(45,[4,5,6,7,0,1,2,3]),(48,[4,5,6,7,0,1,2,3]),(48,[4,5,6,7,0,1,2,3]),(45,[4,5,6,7,0,1,2,3])]
theorem step22_2C : checkList 8 8 disks (part 8 8 step22_2F) step22_2P=true := by decide +kernel
theorem step22_2 : Good 8 8 disks step22_2F := chunk step22_2C

theorem batch22 : Good 8 8 disks f22 := (combine step22_0 (combine step22_1 step22_2))
#print axioms batch22

end Atlas91.G88
