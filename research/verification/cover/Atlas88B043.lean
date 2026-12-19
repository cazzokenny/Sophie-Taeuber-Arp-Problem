import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step43_0F : List Faces := [[(7,0,6),(6,0,5),(5,0,2),(2,0,1),(5,2,4),(4,2,3)]]
def step43_0P : List Link := [(7,[2,3,4,5,6,7,0,1]),(54,[0,1,2,3,4,5,6,7]),(54,[0,1,2,3,4,5,6,7]),(49,[0,1,2,3,4,5,6,7]),(26,[2,3,4,5,6,7,0,1]),(26,[2,3,4,5,6,7,0,1]),(49,[0,1,2,3,4,5,6,7]),(19,[2,3,4,5,6,7,0,1]),(19,[2,3,4,5,6,7,0,1]),(25,[2,3,4,5,6,7,0,1]),(25,[2,3,4,5,6,7,0,1])]
theorem step43_0C : checkList 8 8 disks (part 8 8 step43_0F) step43_0P=true := by decide +kernel
theorem step43_0 : Good 8 8 disks step43_0F := chunk step43_0C

def step43_1F : List Faces := [[(7,0,6),(6,0,5),(5,0,3),(3,0,1),(3,1,2),(5,3,4)]]
def step43_1P : List Link := [(40,[0,1,2,3,4,5,6,7]),(51,[0,1,2,3,4,5,6,7]),(51,[0,1,2,3,4,5,6,7]),(48,[0,1,2,3,4,5,6,7]),(53,[0,1,2,3,4,5,6,7]),(53,[0,1,2,3,4,5,6,7]),(48,[0,1,2,3,4,5,6,7]),(52,[3,4,5,6,7,0,1,2]),(52,[3,4,5,6,7,0,1,2]),(54,[3,4,5,6,7,0,1,2]),(54,[3,4,5,6,7,0,1,2])]
theorem step43_1C : checkList 8 8 disks (part 8 8 step43_1F) step43_1P=true := by decide +kernel
theorem step43_1 : Good 8 8 disks step43_1F := chunk step43_1C

def step43_2F : List Faces := [[(7,0,6),(6,0,5),(5,0,3),(3,0,2),(2,0,1),(5,3,4)]]
def step43_2P : List Link := [(5,[0,1,2,3,4,5,6,7]),(51,[0,1,2,3,4,5,6,7]),(51,[0,1,2,3,4,5,6,7]),(17,[0,1,2,3,4,5,6,7]),(52,[0,1,2,3,4,5,6,7]),(52,[0,1,2,3,4,5,6,7]),(17,[0,1,2,3,4,5,6,7]),(23,[0,1,2,3,4,5,6,7]),(23,[0,1,2,3,4,5,6,7]),(22,[0,1,2,3,4,5,6,7]),(22,[0,1,2,3,4,5,6,7])]
theorem step43_2C : checkList 8 8 disks (part 8 8 step43_2F) step43_2P=true := by decide +kernel
theorem step43_2 : Good 8 8 disks step43_2F := chunk step43_2C

theorem batch43 : Good 8 8 disks f43 := (combine step43_0 (combine step43_1 step43_2))
#print axioms batch43

end Atlas91.G88
