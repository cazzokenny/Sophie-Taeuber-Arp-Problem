import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step15_0F : List Faces := [[(7,0,2),(2,0,1),(7,2,3),(7,3,6),(6,3,4),(6,4,5)]]
def step15_0P : List Link := [(41,[2,3,4,5,6,7,0,1]),(55,[2,3,4,5,6,7,0,1]),(55,[2,3,4,5,6,7,0,1]),(57,[2,3,4,5,6,7,0,1]),(57,[2,3,4,5,6,7,0,1]),(50,[2,3,4,5,6,7,0,1]),(50,[2,3,4,5,6,7,0,1]),(57,[6,7,0,1,2,3,4,5]),(55,[6,7,0,1,2,3,4,5]),(55,[6,7,0,1,2,3,4,5]),(57,[6,7,0,1,2,3,4,5])]
theorem step15_0C : checkList 8 8 disks (part 8 8 step15_0F) step15_0P=true := by decide +kernel
theorem step15_0 : Good 8 8 disks step15_0F := chunk step15_0C

def step15_1F : List Faces := [[(7,0,2),(2,0,1),(7,2,3),(7,3,6),(6,3,5),(5,3,4)]]
def step15_1P : List Link := [(3,[3,4,5,6,7,0,1,2]),(55,[2,3,4,5,6,7,0,1]),(55,[2,3,4,5,6,7,0,1]),(56,[2,3,4,5,6,7,0,1]),(56,[2,3,4,5,6,7,0,1]),(20,[3,4,5,6,7,0,1,2]),(20,[3,4,5,6,7,0,1,2]),(14,[3,4,5,6,7,0,1,2]),(16,[3,4,5,6,7,0,1,2]),(16,[3,4,5,6,7,0,1,2]),(14,[3,4,5,6,7,0,1,2])]
theorem step15_1C : checkList 8 8 disks (part 8 8 step15_1F) step15_1P=true := by decide +kernel
theorem step15_1 : Good 8 8 disks step15_1F := chunk step15_1C

def step15_2F : List Faces := [[(7,0,2),(2,0,1),(7,2,4),(4,2,3),(7,4,5),(7,5,6)]]
def step15_2P : List Link := [(40,[7,0,1,2,3,4,5,6]),(54,[2,3,4,5,6,7,0,1]),(54,[2,3,4,5,6,7,0,1]),(52,[2,3,4,5,6,7,0,1]),(48,[7,0,1,2,3,4,5,6]),(48,[7,0,1,2,3,4,5,6]),(52,[2,3,4,5,6,7,0,1]),(53,[7,0,1,2,3,4,5,6]),(51,[7,0,1,2,3,4,5,6]),(51,[7,0,1,2,3,4,5,6]),(53,[7,0,1,2,3,4,5,6])]
theorem step15_2C : checkList 8 8 disks (part 8 8 step15_2F) step15_2P=true := by decide +kernel
theorem step15_2 : Good 8 8 disks step15_2F := chunk step15_2C

theorem batch15 : Good 8 8 disks f15 := (combine step15_0 (combine step15_1 step15_2))
#print axioms batch15

end Atlas91.G88
