import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step12_0F : List Faces := [[(7,0,1),(7,1,6),(6,1,4),(4,1,3),(3,1,2),(6,4,5)]]
def step12_0P : List Link := [(5,[1,2,3,4,5,6,7,0]),(51,[1,2,3,4,5,6,7,0]),(51,[1,2,3,4,5,6,7,0]),(17,[1,2,3,4,5,6,7,0]),(52,[1,2,3,4,5,6,7,0]),(52,[1,2,3,4,5,6,7,0]),(17,[1,2,3,4,5,6,7,0]),(23,[1,2,3,4,5,6,7,0]),(23,[1,2,3,4,5,6,7,0]),(22,[1,2,3,4,5,6,7,0]),(22,[1,2,3,4,5,6,7,0])]
theorem step12_0C : checkList 8 8 disks (part 8 8 step12_0F) step12_0P=true := by decide +kernel
theorem step12_0 : Good 8 8 disks step12_0F := chunk step12_0C

def step12_1F : List Faces := [[(7,0,1),(7,1,6),(6,1,5),(5,1,2),(5,2,3),(5,3,4)]]
def step12_1P : List Link := [(39,[1,2,3,4,5,6,7,0]),(47,[1,2,3,4,5,6,7,0]),(47,[1,2,3,4,5,6,7,0]),(46,[1,2,3,4,5,6,7,0]),(46,[1,2,3,4,5,6,7,0]),(50,[1,2,3,4,5,6,7,0]),(50,[1,2,3,4,5,6,7,0]),(46,[5,6,7,0,1,2,3,4]),(46,[5,6,7,0,1,2,3,4]),(47,[5,6,7,0,1,2,3,4]),(47,[5,6,7,0,1,2,3,4])]
theorem step12_1C : checkList 8 8 disks (part 8 8 step12_1F) step12_1P=true := by decide +kernel
theorem step12_1 : Good 8 8 disks step12_1F := chunk step12_1C

def step12_2F : List Faces := [[(7,0,1),(7,1,6),(6,1,5),(5,1,2),(5,2,4),(4,2,3)]]
def step12_2P : List Link := [(38,[1,2,3,4,5,6,7,0]),(47,[1,2,3,4,5,6,7,0]),(47,[1,2,3,4,5,6,7,0]),(45,[1,2,3,4,5,6,7,0]),(45,[1,2,3,4,5,6,7,0]),(20,[2,3,4,5,6,7,0,1]),(20,[2,3,4,5,6,7,0,1]),(28,[2,3,4,5,6,7,0,1]),(28,[2,3,4,5,6,7,0,1]),(27,[2,3,4,5,6,7,0,1]),(27,[2,3,4,5,6,7,0,1])]
theorem step12_2C : checkList 8 8 disks (part 8 8 step12_2F) step12_2P=true := by decide +kernel
theorem step12_2 : Good 8 8 disks step12_2F := chunk step12_2C

theorem batch12 : Good 8 8 disks f12 := (combine step12_0 (combine step12_1 step12_2))
#print axioms batch12

end Atlas91.G88
