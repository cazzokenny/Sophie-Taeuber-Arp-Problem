import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step9_0F : List Faces := [[(7,0,1),(7,1,5),(5,1,4),(4,1,3),(3,1,2),(7,5,6)]]
def step9_0P : List Link := [(2,[1,2,3,4,5,6,7,0]),(61,[1,2,3,4,5,6,7,0]),(61,[1,2,3,4,5,6,7,0]),(32,[1,2,3,4,5,6,7,0]),(32,[1,2,3,4,5,6,7,0]),(13,[1,2,3,4,5,6,7,0]),(19,[1,2,3,4,5,6,7,0]),(19,[1,2,3,4,5,6,7,0]),(13,[1,2,3,4,5,6,7,0]),(15,[1,2,3,4,5,6,7,0]),(15,[1,2,3,4,5,6,7,0])]
theorem step9_0C : checkList 8 8 disks (part 8 8 step9_0F) step9_0P=true := by decide +kernel
theorem step9_0 : Good 8 8 disks step9_0F := chunk step9_0C

def step9_1F : List Faces := [[(7,0,1),(7,1,6),(6,1,2),(6,2,3),(6,3,4),(6,4,5)]]
def step9_1P : List Link := [(36,[6,7,0,1,2,3,4,5]),(59,[1,2,3,4,5,6,7,0]),(59,[1,2,3,4,5,6,7,0]),(58,[1,2,3,4,5,6,7,0]),(58,[1,2,3,4,5,6,7,0]),(48,[6,7,0,1,2,3,4,5]),(48,[6,7,0,1,2,3,4,5]),(45,[6,7,0,1,2,3,4,5]),(45,[6,7,0,1,2,3,4,5]),(43,[6,7,0,1,2,3,4,5]),(43,[6,7,0,1,2,3,4,5])]
theorem step9_1C : checkList 8 8 disks (part 8 8 step9_1F) step9_1P=true := by decide +kernel
theorem step9_1 : Good 8 8 disks step9_1F := chunk step9_1C

def step9_2F : List Faces := [[(7,0,1),(7,1,6),(6,1,2),(6,2,3),(6,3,5),(5,3,4)]]
def step9_2P : List Link := [(10,[3,4,5,6,7,0,1,2]),(59,[1,2,3,4,5,6,7,0]),(59,[1,2,3,4,5,6,7,0]),(57,[1,2,3,4,5,6,7,0]),(57,[1,2,3,4,5,6,7,0]),(26,[3,4,5,6,7,0,1,2]),(26,[3,4,5,6,7,0,1,2]),(29,[3,4,5,6,7,0,1,2]),(29,[3,4,5,6,7,0,1,2]),(31,[3,4,5,6,7,0,1,2]),(31,[3,4,5,6,7,0,1,2])]
theorem step9_2C : checkList 8 8 disks (part 8 8 step9_2F) step9_2P=true := by decide +kernel
theorem step9_2 : Good 8 8 disks step9_2F := chunk step9_2C

theorem batch9 : Good 8 8 disks f9 := (combine step9_0 (combine step9_1 step9_2))
#print axioms batch9

end Atlas91.G88
