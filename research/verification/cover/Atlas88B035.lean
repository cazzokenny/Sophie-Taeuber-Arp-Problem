import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step35_0F : List Faces := [[(7,0,6),(6,0,1),(6,1,5),(5,1,2),(5,2,4),(4,2,3)]]
def step35_0P : List Link := [(8,[2,3,4,5,6,7,0,1]),(27,[6,7,0,1,2,3,4,5]),(27,[6,7,0,1,2,3,4,5]),(29,[6,7,0,1,2,3,4,5]),(29,[6,7,0,1,2,3,4,5]),(21,[2,3,4,5,6,7,0,1]),(21,[2,3,4,5,6,7,0,1]),(29,[2,3,4,5,6,7,0,1]),(29,[2,3,4,5,6,7,0,1]),(27,[2,3,4,5,6,7,0,1]),(27,[2,3,4,5,6,7,0,1])]
theorem step35_0C : checkList 8 8 disks (part 8 8 step35_0F) step35_0P=true := by decide +kernel
theorem step35_0 : Good 8 8 disks step35_0F := chunk step35_0C

def step35_1F : List Faces := [[(7,0,6),(6,0,1),(6,1,5),(5,1,3),(3,1,2),(5,3,4)]]
def step35_1P : List Link := [(9,[6,7,0,1,2,3,4,5]),(30,[6,7,0,1,2,3,4,5]),(28,[6,7,0,1,2,3,4,5]),(28,[6,7,0,1,2,3,4,5]),(30,[6,7,0,1,2,3,4,5]),(24,[6,7,0,1,2,3,4,5]),(24,[6,7,0,1,2,3,4,5]),(33,[6,7,0,1,2,3,4,5]),(33,[6,7,0,1,2,3,4,5]),(34,[1,2,3,4,5,6,7,0]),(34,[1,2,3,4,5,6,7,0])]
theorem step35_1C : checkList 8 8 disks (part 8 8 step35_1F) step35_1P=true := by decide +kernel
theorem step35_1 : Good 8 8 disks step35_1F := chunk step35_1C

def step35_2F : List Faces := [[(7,0,6),(6,0,1),(6,1,5),(5,1,4),(4,1,2),(4,2,3)]]
def step35_2P : List Link := [(10,[6,7,0,1,2,3,4,5]),(31,[6,7,0,1,2,3,4,5]),(31,[6,7,0,1,2,3,4,5]),(29,[6,7,0,1,2,3,4,5]),(29,[6,7,0,1,2,3,4,5]),(26,[6,7,0,1,2,3,4,5]),(26,[6,7,0,1,2,3,4,5]),(57,[4,5,6,7,0,1,2,3]),(57,[4,5,6,7,0,1,2,3]),(59,[4,5,6,7,0,1,2,3]),(59,[4,5,6,7,0,1,2,3])]
theorem step35_2C : checkList 8 8 disks (part 8 8 step35_2F) step35_2P=true := by decide +kernel
theorem step35_2 : Good 8 8 disks step35_2F := chunk step35_2C

theorem batch35 : Good 8 8 disks f35 := (combine step35_0 (combine step35_1 step35_2))
#print axioms batch35

end Atlas91.G88
