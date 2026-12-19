import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step4_0F : List Faces := [[(7,0,1),(7,1,2),(7,2,6),(6,2,5),(5,2,3),(5,3,4)]]
def step4_0P : List Link := [(10,[7,0,1,2,3,4,5,6]),(31,[7,0,1,2,3,4,5,6]),(31,[7,0,1,2,3,4,5,6]),(29,[7,0,1,2,3,4,5,6]),(29,[7,0,1,2,3,4,5,6]),(26,[7,0,1,2,3,4,5,6]),(26,[7,0,1,2,3,4,5,6]),(57,[5,6,7,0,1,2,3,4]),(57,[5,6,7,0,1,2,3,4]),(59,[5,6,7,0,1,2,3,4]),(59,[5,6,7,0,1,2,3,4])]
theorem step4_0C : checkList 8 8 disks (part 8 8 step4_0F) step4_0P=true := by decide +kernel
theorem step4_0 : Good 8 8 disks step4_0F := chunk step4_0C

def step4_1F : List Faces := [[(7,0,1),(7,1,2),(7,2,6),(6,2,5),(5,2,4),(4,2,3)]]
def step4_1P : List Link := [(1,[2,3,4,5,6,7,0,1]),(31,[7,0,1,2,3,4,5,6]),(31,[7,0,1,2,3,4,5,6]),(30,[7,0,1,2,3,4,5,6]),(30,[7,0,1,2,3,4,5,6]),(18,[2,3,4,5,6,7,0,1]),(18,[2,3,4,5,6,7,0,1]),(14,[2,3,4,5,6,7,0,1]),(14,[2,3,4,5,6,7,0,1]),(12,[2,3,4,5,6,7,0,1]),(12,[2,3,4,5,6,7,0,1])]
theorem step4_1C : checkList 8 8 disks (part 8 8 step4_1F) step4_1P=true := by decide +kernel
theorem step4_1 : Good 8 8 disks step4_1F := chunk step4_1C

def step4_2F : List Faces := [[(7,0,1),(7,1,3),(3,1,2),(7,3,4),(7,4,5),(7,5,6)]]
def step4_2P : List Link := [(37,[7,0,1,2,3,4,5,6]),(34,[7,0,1,2,3,4,5,6]),(34,[7,0,1,2,3,4,5,6]),(60,[7,0,1,2,3,4,5,6]),(60,[7,0,1,2,3,4,5,6]),(49,[7,0,1,2,3,4,5,6]),(44,[7,0,1,2,3,4,5,6]),(44,[7,0,1,2,3,4,5,6]),(49,[7,0,1,2,3,4,5,6]),(46,[7,0,1,2,3,4,5,6]),(46,[7,0,1,2,3,4,5,6])]
theorem step4_2C : checkList 8 8 disks (part 8 8 step4_2F) step4_2P=true := by decide +kernel
theorem step4_2 : Good 8 8 disks step4_2F := chunk step4_2C

theorem batch4 : Good 8 8 disks f4 := (combine step4_0 (combine step4_1 step4_2))
#print axioms batch4

end Atlas91.G88
