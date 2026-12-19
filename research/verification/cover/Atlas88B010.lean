import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step10_0F : List Faces := [[(7,0,1),(7,1,6),(6,1,2),(6,2,4),(4,2,3),(6,4,5)]]
def step10_0P : List Link := [(42,[1,2,3,4,5,6,7,0]),(56,[1,2,3,4,5,6,7,0]),(58,[1,2,3,4,5,6,7,0]),(58,[1,2,3,4,5,6,7,0]),(56,[1,2,3,4,5,6,7,0]),(53,[1,2,3,4,5,6,7,0]),(53,[1,2,3,4,5,6,7,0]),(33,[7,0,1,2,3,4,5,6]),(33,[7,0,1,2,3,4,5,6]),(61,[6,7,0,1,2,3,4,5]),(61,[6,7,0,1,2,3,4,5])]
theorem step10_0C : checkList 8 8 disks (part 8 8 step10_0F) step10_0P=true := by decide +kernel
theorem step10_0 : Good 8 8 disks step10_0F := chunk step10_0C

def step10_1F : List Faces := [[(7,0,1),(7,1,6),(6,1,2),(6,2,5),(5,2,3),(5,3,4)]]
def step10_1P : List Link := [(41,[1,2,3,4,5,6,7,0]),(55,[1,2,3,4,5,6,7,0]),(55,[1,2,3,4,5,6,7,0]),(57,[1,2,3,4,5,6,7,0]),(57,[1,2,3,4,5,6,7,0]),(50,[1,2,3,4,5,6,7,0]),(50,[1,2,3,4,5,6,7,0]),(57,[5,6,7,0,1,2,3,4]),(57,[5,6,7,0,1,2,3,4]),(55,[5,6,7,0,1,2,3,4]),(55,[5,6,7,0,1,2,3,4])]
theorem step10_1C : checkList 8 8 disks (part 8 8 step10_1F) step10_1P=true := by decide +kernel
theorem step10_1 : Good 8 8 disks step10_1F := chunk step10_1C

def step10_2F : List Faces := [[(7,0,1),(7,1,6),(6,1,2),(6,2,5),(5,2,4),(4,2,3)]]
def step10_2P : List Link := [(3,[2,3,4,5,6,7,0,1]),(55,[1,2,3,4,5,6,7,0]),(55,[1,2,3,4,5,6,7,0]),(56,[1,2,3,4,5,6,7,0]),(56,[1,2,3,4,5,6,7,0]),(20,[2,3,4,5,6,7,0,1]),(20,[2,3,4,5,6,7,0,1]),(14,[2,3,4,5,6,7,0,1]),(14,[2,3,4,5,6,7,0,1]),(16,[2,3,4,5,6,7,0,1]),(16,[2,3,4,5,6,7,0,1])]
theorem step10_2C : checkList 8 8 disks (part 8 8 step10_2F) step10_2P=true := by decide +kernel
theorem step10_2 : Good 8 8 disks step10_2F := chunk step10_2C

theorem batch10 : Good 8 8 disks f10 := (combine step10_0 (combine step10_1 step10_2))
#print axioms batch10

end Atlas91.G88
