import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step33_0F : List Faces := [[(7,0,6),(6,0,1),(6,1,2),(6,2,5),(5,2,4),(4,2,3)]]
def step33_0P : List Link := [(4,[2,3,4,5,6,7,0,1]),(16,[6,7,0,1,2,3,4,5]),(16,[6,7,0,1,2,3,4,5]),(15,[6,7,0,1,2,3,4,5]),(15,[6,7,0,1,2,3,4,5]),(21,[2,3,4,5,6,7,0,1]),(21,[2,3,4,5,6,7,0,1]),(15,[2,3,4,5,6,7,0,1]),(15,[2,3,4,5,6,7,0,1]),(16,[2,3,4,5,6,7,0,1]),(16,[2,3,4,5,6,7,0,1])]
theorem step33_0C : checkList 8 8 disks (part 8 8 step33_0F) step33_0P=true := by decide +kernel
theorem step33_0 : Good 8 8 disks step33_0F := chunk step33_0C

def step33_1F : List Faces := [[(7,0,6),(6,0,1),(6,1,3),(3,1,2),(6,3,4),(6,4,5)]]
def step33_1P : List Link := [(5,[6,7,0,1,2,3,4,5]),(22,[6,7,0,1,2,3,4,5]),(22,[6,7,0,1,2,3,4,5]),(23,[6,7,0,1,2,3,4,5]),(17,[6,7,0,1,2,3,4,5]),(17,[6,7,0,1,2,3,4,5]),(23,[6,7,0,1,2,3,4,5]),(52,[6,7,0,1,2,3,4,5]),(52,[6,7,0,1,2,3,4,5]),(51,[6,7,0,1,2,3,4,5]),(51,[6,7,0,1,2,3,4,5])]
theorem step33_1C : checkList 8 8 disks (part 8 8 step33_1F) step33_1P=true := by decide +kernel
theorem step33_1 : Good 8 8 disks step33_1F := chunk step33_1C

def step33_2F : List Faces := [[(7,0,6),(6,0,1),(6,1,3),(3,1,2),(6,3,5),(5,3,4)]]
def step33_2P : List Link := [(6,[6,7,0,1,2,3,4,5]),(22,[6,7,0,1,2,3,4,5]),(22,[6,7,0,1,2,3,4,5]),(24,[6,7,0,1,2,3,4,5]),(18,[6,7,0,1,2,3,4,5]),(18,[6,7,0,1,2,3,4,5]),(24,[6,7,0,1,2,3,4,5]),(23,[3,4,5,6,7,0,1,2]),(23,[3,4,5,6,7,0,1,2]),(25,[3,4,5,6,7,0,1,2]),(25,[3,4,5,6,7,0,1,2])]
theorem step33_2C : checkList 8 8 disks (part 8 8 step33_2F) step33_2P=true := by decide +kernel
theorem step33_2 : Good 8 8 disks step33_2F := chunk step33_2C

theorem batch33 : Good 8 8 disks f33 := (combine step33_0 (combine step33_1 step33_2))
#print axioms batch33

end Atlas91.G88
