import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step25_0F : List Faces := [[(7,0,4),(4,0,3),(3,0,1),(3,1,2),(7,4,5),(7,5,6)]]
def step25_0P : List Link := [(41,[3,4,5,6,7,0,1,2]),(55,[3,4,5,6,7,0,1,2]),(55,[3,4,5,6,7,0,1,2]),(55,[7,0,1,2,3,4,5,6]),(55,[7,0,1,2,3,4,5,6]),(57,[7,0,1,2,3,4,5,6]),(57,[7,0,1,2,3,4,5,6]),(57,[3,4,5,6,7,0,1,2]),(50,[3,4,5,6,7,0,1,2]),(50,[3,4,5,6,7,0,1,2]),(57,[3,4,5,6,7,0,1,2])]
theorem step25_0C : checkList 8 8 disks (part 8 8 step25_0F) step25_0P=true := by decide +kernel
theorem step25_0 : Good 8 8 disks step25_0F := chunk step25_0C

def step25_1F : List Faces := [[(7,0,4),(4,0,3),(3,0,1),(3,1,2),(7,4,6),(6,4,5)]]
def step25_1P : List Link := [(3,[4,5,6,7,0,1,2,3]),(55,[3,4,5,6,7,0,1,2]),(55,[3,4,5,6,7,0,1,2]),(16,[4,5,6,7,0,1,2,3]),(16,[4,5,6,7,0,1,2,3]),(14,[4,5,6,7,0,1,2,3]),(14,[4,5,6,7,0,1,2,3]),(56,[3,4,5,6,7,0,1,2]),(20,[4,5,6,7,0,1,2,3]),(20,[4,5,6,7,0,1,2,3]),(56,[3,4,5,6,7,0,1,2])]
theorem step25_1C : checkList 8 8 disks (part 8 8 step25_1F) step25_1P=true := by decide +kernel
theorem step25_1 : Good 8 8 disks step25_1F := chunk step25_1C

def step25_2F : List Faces := [[(7,0,4),(4,0,3),(3,0,2),(2,0,1),(7,4,5),(7,5,6)]]
def step25_2P : List Link := [(3,[0,1,2,3,4,5,6,7]),(16,[0,1,2,3,4,5,6,7]),(16,[0,1,2,3,4,5,6,7]),(55,[7,0,1,2,3,4,5,6]),(55,[7,0,1,2,3,4,5,6]),(56,[7,0,1,2,3,4,5,6]),(56,[7,0,1,2,3,4,5,6]),(14,[0,1,2,3,4,5,6,7]),(20,[0,1,2,3,4,5,6,7]),(20,[0,1,2,3,4,5,6,7]),(14,[0,1,2,3,4,5,6,7])]
theorem step25_2C : checkList 8 8 disks (part 8 8 step25_2F) step25_2P=true := by decide +kernel
theorem step25_2 : Good 8 8 disks step25_2F := chunk step25_2C

theorem batch25 : Good 8 8 disks f25 := (combine step25_0 (combine step25_1 step25_2))
#print axioms batch25

end Atlas91.G88
