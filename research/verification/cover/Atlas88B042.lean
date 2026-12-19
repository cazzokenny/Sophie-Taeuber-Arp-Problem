import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step42_0F : List Faces := [[(7,0,6),(6,0,5),(5,0,1),(5,1,4),(4,1,2),(4,2,3)]]
def step42_0P : List Link := [(41,[0,1,2,3,4,5,6,7]),(55,[0,1,2,3,4,5,6,7]),(55,[0,1,2,3,4,5,6,7]),(57,[0,1,2,3,4,5,6,7]),(57,[0,1,2,3,4,5,6,7]),(50,[0,1,2,3,4,5,6,7]),(50,[0,1,2,3,4,5,6,7]),(57,[4,5,6,7,0,1,2,3]),(57,[4,5,6,7,0,1,2,3]),(55,[4,5,6,7,0,1,2,3]),(55,[4,5,6,7,0,1,2,3])]
theorem step42_0C : checkList 8 8 disks (part 8 8 step42_0F) step42_0P=true := by decide +kernel
theorem step42_0 : Good 8 8 disks step42_0F := chunk step42_0C

def step42_1F : List Faces := [[(7,0,6),(6,0,5),(5,0,1),(5,1,4),(4,1,3),(3,1,2)]]
def step42_1P : List Link := [(3,[1,2,3,4,5,6,7,0]),(55,[0,1,2,3,4,5,6,7]),(55,[0,1,2,3,4,5,6,7]),(56,[0,1,2,3,4,5,6,7]),(56,[0,1,2,3,4,5,6,7]),(20,[1,2,3,4,5,6,7,0]),(20,[1,2,3,4,5,6,7,0]),(14,[1,2,3,4,5,6,7,0]),(14,[1,2,3,4,5,6,7,0]),(16,[1,2,3,4,5,6,7,0]),(16,[1,2,3,4,5,6,7,0])]
theorem step42_1C : checkList 8 8 disks (part 8 8 step42_1F) step42_1P=true := by decide +kernel
theorem step42_1 : Good 8 8 disks step42_1F := chunk step42_1C

def step42_2F : List Faces := [[(7,0,6),(6,0,5),(5,0,2),(2,0,1),(5,2,3),(5,3,4)]]
def step42_2P : List Link := [(40,[5,6,7,0,1,2,3,4]),(54,[0,1,2,3,4,5,6,7]),(54,[0,1,2,3,4,5,6,7]),(52,[0,1,2,3,4,5,6,7]),(48,[5,6,7,0,1,2,3,4]),(48,[5,6,7,0,1,2,3,4]),(52,[0,1,2,3,4,5,6,7]),(53,[5,6,7,0,1,2,3,4]),(53,[5,6,7,0,1,2,3,4]),(51,[5,6,7,0,1,2,3,4]),(51,[5,6,7,0,1,2,3,4])]
theorem step42_2C : checkList 8 8 disks (part 8 8 step42_2F) step42_2P=true := by decide +kernel
theorem step42_2 : Good 8 8 disks step42_2F := chunk step42_2C

theorem batch42 : Good 8 8 disks f42 := (combine step42_0 (combine step42_1 step42_2))
#print axioms batch42

end Atlas91.G88
