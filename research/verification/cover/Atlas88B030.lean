import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step30_0F : List Faces := [[(7,0,5),(5,0,4),(4,0,1),(4,1,3),(3,1,2),(7,5,6)]]
def step30_0P : List Link := [(8,[1,2,3,4,5,6,7,0]),(27,[5,6,7,0,1,2,3,4]),(27,[5,6,7,0,1,2,3,4]),(29,[5,6,7,0,1,2,3,4]),(29,[5,6,7,0,1,2,3,4]),(21,[1,2,3,4,5,6,7,0]),(21,[1,2,3,4,5,6,7,0]),(27,[1,2,3,4,5,6,7,0]),(29,[1,2,3,4,5,6,7,0]),(29,[1,2,3,4,5,6,7,0]),(27,[1,2,3,4,5,6,7,0])]
theorem step30_0C : checkList 8 8 disks (part 8 8 step30_0F) step30_0P=true := by decide +kernel
theorem step30_0 : Good 8 8 disks step30_0F := chunk step30_0C

def step30_1F : List Faces := [[(7,0,5),(5,0,4),(4,0,2),(2,0,1),(4,2,3),(7,5,6)]]
def step30_1P : List Link := [(9,[5,6,7,0,1,2,3,4]),(30,[5,6,7,0,1,2,3,4]),(28,[5,6,7,0,1,2,3,4]),(28,[5,6,7,0,1,2,3,4]),(30,[5,6,7,0,1,2,3,4]),(24,[5,6,7,0,1,2,3,4]),(24,[5,6,7,0,1,2,3,4]),(34,[0,1,2,3,4,5,6,7]),(33,[5,6,7,0,1,2,3,4]),(33,[5,6,7,0,1,2,3,4]),(34,[0,1,2,3,4,5,6,7])]
theorem step30_1C : checkList 8 8 disks (part 8 8 step30_1F) step30_1P=true := by decide +kernel
theorem step30_1 : Good 8 8 disks step30_1F := chunk step30_1C

def step30_2F : List Faces := [[(7,0,5),(5,0,4),(4,0,3),(3,0,1),(3,1,2),(7,5,6)]]
def step30_2P : List Link := [(10,[5,6,7,0,1,2,3,4]),(31,[5,6,7,0,1,2,3,4]),(31,[5,6,7,0,1,2,3,4]),(29,[5,6,7,0,1,2,3,4]),(29,[5,6,7,0,1,2,3,4]),(26,[5,6,7,0,1,2,3,4]),(26,[5,6,7,0,1,2,3,4]),(59,[3,4,5,6,7,0,1,2]),(57,[3,4,5,6,7,0,1,2]),(57,[3,4,5,6,7,0,1,2]),(59,[3,4,5,6,7,0,1,2])]
theorem step30_2C : checkList 8 8 disks (part 8 8 step30_2F) step30_2P=true := by decide +kernel
theorem step30_2 : Good 8 8 disks step30_2F := chunk step30_2C

theorem batch30 : Good 8 8 disks f30 := (combine step30_0 (combine step30_1 step30_2))
#print axioms batch30

end Atlas91.G88
