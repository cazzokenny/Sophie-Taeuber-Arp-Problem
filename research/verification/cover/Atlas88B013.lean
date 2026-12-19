import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step13_0F : List Faces := [[(7,0,1),(7,1,6),(6,1,5),(5,1,3),(3,1,2),(5,3,4)]]
def step13_0P : List Link := [(37,[1,2,3,4,5,6,7,0]),(44,[1,2,3,4,5,6,7,0]),(46,[1,2,3,4,5,6,7,0]),(46,[1,2,3,4,5,6,7,0]),(44,[1,2,3,4,5,6,7,0]),(49,[1,2,3,4,5,6,7,0]),(49,[1,2,3,4,5,6,7,0]),(60,[1,2,3,4,5,6,7,0]),(60,[1,2,3,4,5,6,7,0]),(34,[1,2,3,4,5,6,7,0]),(34,[1,2,3,4,5,6,7,0])]
theorem step13_0C : checkList 8 8 disks (part 8 8 step13_0F) step13_0P=true := by decide +kernel
theorem step13_0 : Good 8 8 disks step13_0F := chunk step13_0C

def step13_1F : List Faces := [[(7,0,1),(7,1,6),(6,1,5),(5,1,4),(4,1,2),(4,2,3)]]
def step13_1P : List Link := [(36,[1,2,3,4,5,6,7,0]),(43,[1,2,3,4,5,6,7,0]),(43,[1,2,3,4,5,6,7,0]),(45,[1,2,3,4,5,6,7,0]),(45,[1,2,3,4,5,6,7,0]),(48,[1,2,3,4,5,6,7,0]),(48,[1,2,3,4,5,6,7,0]),(58,[4,5,6,7,0,1,2,3]),(58,[4,5,6,7,0,1,2,3]),(59,[4,5,6,7,0,1,2,3]),(59,[4,5,6,7,0,1,2,3])]
theorem step13_1C : checkList 8 8 disks (part 8 8 step13_1F) step13_1P=true := by decide +kernel
theorem step13_1 : Good 8 8 disks step13_1F := chunk step13_1C

def step13_2F : List Faces := [[(7,0,1),(7,1,6),(6,1,5),(5,1,4),(4,1,3),(3,1,2)]]
def step13_2P : List Link := [(0,[1,2,3,4,5,6,7,0]),(43,[1,2,3,4,5,6,7,0]),(43,[1,2,3,4,5,6,7,0]),(44,[1,2,3,4,5,6,7,0]),(44,[1,2,3,4,5,6,7,0]),(17,[1,2,3,4,5,6,7,0]),(17,[1,2,3,4,5,6,7,0]),(13,[1,2,3,4,5,6,7,0]),(13,[1,2,3,4,5,6,7,0]),(12,[1,2,3,4,5,6,7,0]),(12,[1,2,3,4,5,6,7,0])]
theorem step13_2C : checkList 8 8 disks (part 8 8 step13_2F) step13_2P=true := by decide +kernel
theorem step13_2 : Good 8 8 disks step13_2F := chunk step13_2C

theorem batch13 : Good 8 8 disks f13 := (combine step13_0 (combine step13_1 step13_2))
#print axioms batch13

end Atlas91.G88
