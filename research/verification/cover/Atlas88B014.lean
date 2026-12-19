import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step14_0F : List Faces := [[(7,0,2),(2,0,1),(7,2,3),(7,3,4),(7,4,5),(7,5,6)]]
def step14_0P : List Link := [(36,[7,0,1,2,3,4,5,6]),(59,[2,3,4,5,6,7,0,1]),(59,[2,3,4,5,6,7,0,1]),(58,[2,3,4,5,6,7,0,1]),(58,[2,3,4,5,6,7,0,1]),(48,[7,0,1,2,3,4,5,6]),(48,[7,0,1,2,3,4,5,6]),(45,[7,0,1,2,3,4,5,6]),(43,[7,0,1,2,3,4,5,6]),(43,[7,0,1,2,3,4,5,6]),(45,[7,0,1,2,3,4,5,6])]
theorem step14_0C : checkList 8 8 disks (part 8 8 step14_0F) step14_0P=true := by decide +kernel
theorem step14_0 : Good 8 8 disks step14_0F := chunk step14_0C

def step14_1F : List Faces := [[(7,0,2),(2,0,1),(7,2,3),(7,3,4),(7,4,6),(6,4,5)]]
def step14_1P : List Link := [(10,[4,5,6,7,0,1,2,3]),(59,[2,3,4,5,6,7,0,1]),(59,[2,3,4,5,6,7,0,1]),(57,[2,3,4,5,6,7,0,1]),(57,[2,3,4,5,6,7,0,1]),(26,[4,5,6,7,0,1,2,3]),(26,[4,5,6,7,0,1,2,3]),(29,[4,5,6,7,0,1,2,3]),(31,[4,5,6,7,0,1,2,3]),(31,[4,5,6,7,0,1,2,3]),(29,[4,5,6,7,0,1,2,3])]
theorem step14_1C : checkList 8 8 disks (part 8 8 step14_1F) step14_1P=true := by decide +kernel
theorem step14_1 : Good 8 8 disks step14_1F := chunk step14_1C

def step14_2F : List Faces := [[(7,0,2),(2,0,1),(7,2,3),(7,3,5),(5,3,4),(7,5,6)]]
def step14_2P : List Link := [(42,[2,3,4,5,6,7,0,1]),(56,[2,3,4,5,6,7,0,1]),(58,[2,3,4,5,6,7,0,1]),(58,[2,3,4,5,6,7,0,1]),(56,[2,3,4,5,6,7,0,1]),(53,[2,3,4,5,6,7,0,1]),(53,[2,3,4,5,6,7,0,1]),(33,[0,1,2,3,4,5,6,7]),(61,[7,0,1,2,3,4,5,6]),(61,[7,0,1,2,3,4,5,6]),(33,[0,1,2,3,4,5,6,7])]
theorem step14_2C : checkList 8 8 disks (part 8 8 step14_2F) step14_2P=true := by decide +kernel
theorem step14_2 : Good 8 8 disks step14_2F := chunk step14_2C

theorem batch14 : Good 8 8 disks f14 := (combine step14_0 (combine step14_1 step14_2))
#print axioms batch14

end Atlas91.G88
