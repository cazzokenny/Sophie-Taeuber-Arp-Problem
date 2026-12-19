import Atlas88Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step40_0F : List Faces := [[(7,0,6),(6,0,4),(4,0,2),(2,0,1),(4,2,3),(6,4,5)]]
def step40_0P : List Link := [(11,[0,1,2,3,4,5,6,7]),(32,[0,1,2,3,4,5,6,7]),(60,[4,5,6,7,0,1,2,3]),(60,[4,5,6,7,0,1,2,3]),(32,[0,1,2,3,4,5,6,7]),(60,[0,1,2,3,4,5,6,7]),(35,[0,1,2,3,4,5,6,7]),(35,[0,1,2,3,4,5,6,7]),(60,[0,1,2,3,4,5,6,7]),(32,[4,5,6,7,0,1,2,3]),(32,[4,5,6,7,0,1,2,3])]
theorem step40_0C : checkList 8 8 disks (part 8 8 step40_0F) step40_0P=true := by decide +kernel
theorem step40_0 : Good 8 8 disks step40_0F := chunk step40_0C

def step40_1F : List Faces := [[(7,0,6),(6,0,4),(4,0,3),(3,0,1),(3,1,2),(6,4,5)]]
def step40_1P : List Link := [(42,[3,4,5,6,7,0,1,2]),(61,[0,1,2,3,4,5,6,7]),(61,[0,1,2,3,4,5,6,7]),(33,[1,2,3,4,5,6,7,0]),(33,[1,2,3,4,5,6,7,0]),(58,[3,4,5,6,7,0,1,2]),(53,[3,4,5,6,7,0,1,2]),(53,[3,4,5,6,7,0,1,2]),(58,[3,4,5,6,7,0,1,2]),(56,[3,4,5,6,7,0,1,2]),(56,[3,4,5,6,7,0,1,2])]
theorem step40_1C : checkList 8 8 disks (part 8 8 step40_1F) step40_1P=true := by decide +kernel
theorem step40_1 : Good 8 8 disks step40_1F := chunk step40_1C

def step40_2F : List Faces := [[(7,0,6),(6,0,4),(4,0,3),(3,0,2),(2,0,1),(6,4,5)]]
def step40_2P : List Link := [(2,[0,1,2,3,4,5,6,7]),(61,[0,1,2,3,4,5,6,7]),(61,[0,1,2,3,4,5,6,7]),(32,[0,1,2,3,4,5,6,7]),(32,[0,1,2,3,4,5,6,7]),(13,[0,1,2,3,4,5,6,7]),(19,[0,1,2,3,4,5,6,7]),(19,[0,1,2,3,4,5,6,7]),(13,[0,1,2,3,4,5,6,7]),(15,[0,1,2,3,4,5,6,7]),(15,[0,1,2,3,4,5,6,7])]
theorem step40_2C : checkList 8 8 disks (part 8 8 step40_2F) step40_2P=true := by decide +kernel
theorem step40_2 : Good 8 8 disks step40_2F := chunk step40_2C

theorem batch40 : Good 8 8 disks f40 := (combine step40_0 (combine step40_1 step40_2))
#print axioms batch40

end Atlas91.G88
