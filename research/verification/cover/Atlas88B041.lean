import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step41_0F : List Faces := [[(7,0,6),(6,0,5),(5,0,1),(5,1,2),(5,2,3),(5,3,4)]]
def step41_0P : List Link := [(36,[5,6,7,0,1,2,3,4]),(59,[0,1,2,3,4,5,6,7]),(59,[0,1,2,3,4,5,6,7]),(58,[0,1,2,3,4,5,6,7]),(58,[0,1,2,3,4,5,6,7]),(48,[5,6,7,0,1,2,3,4]),(48,[5,6,7,0,1,2,3,4]),(45,[5,6,7,0,1,2,3,4]),(45,[5,6,7,0,1,2,3,4]),(43,[5,6,7,0,1,2,3,4]),(43,[5,6,7,0,1,2,3,4])]
theorem step41_0C : checkList 8 8 disks (part 8 8 step41_0F) step41_0P=true := by decide +kernel
theorem step41_0 : Good 8 8 disks step41_0F := chunk step41_0C

def step41_1F : List Faces := [[(7,0,6),(6,0,5),(5,0,1),(5,1,2),(5,2,4),(4,2,3)]]
def step41_1P : List Link := [(10,[2,3,4,5,6,7,0,1]),(59,[0,1,2,3,4,5,6,7]),(59,[0,1,2,3,4,5,6,7]),(57,[0,1,2,3,4,5,6,7]),(57,[0,1,2,3,4,5,6,7]),(26,[2,3,4,5,6,7,0,1]),(26,[2,3,4,5,6,7,0,1]),(29,[2,3,4,5,6,7,0,1]),(29,[2,3,4,5,6,7,0,1]),(31,[2,3,4,5,6,7,0,1]),(31,[2,3,4,5,6,7,0,1])]
theorem step41_1C : checkList 8 8 disks (part 8 8 step41_1F) step41_1P=true := by decide +kernel
theorem step41_1 : Good 8 8 disks step41_1F := chunk step41_1C

def step41_2F : List Faces := [[(7,0,6),(6,0,5),(5,0,1),(5,1,3),(3,1,2),(5,3,4)]]
def step41_2P : List Link := [(42,[0,1,2,3,4,5,6,7]),(56,[0,1,2,3,4,5,6,7]),(58,[0,1,2,3,4,5,6,7]),(58,[0,1,2,3,4,5,6,7]),(56,[0,1,2,3,4,5,6,7]),(53,[0,1,2,3,4,5,6,7]),(53,[0,1,2,3,4,5,6,7]),(33,[6,7,0,1,2,3,4,5]),(33,[6,7,0,1,2,3,4,5]),(61,[5,6,7,0,1,2,3,4]),(61,[5,6,7,0,1,2,3,4])]
theorem step41_2C : checkList 8 8 disks (part 8 8 step41_2F) step41_2P=true := by decide +kernel
theorem step41_2 : Good 8 8 disks step41_2F := chunk step41_2C

theorem batch41 : Good 8 8 disks f41 := (combine step41_0 (combine step41_1 step41_2))
#print axioms batch41

end Atlas91.G88
