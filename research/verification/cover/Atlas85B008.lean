import Atlas85Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G85
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step8_0F : List Faces := [[(4,0,3),(3,0,5),(5,0,1),(5,1,6),(6,1,7),(7,1,2),(7,2,3),(7,3,6),(6,3,5)]]
def step8_0P : List Link := [(1,[3,4,0,1,2,5,6,7]),(15,[3,4,0,1,2,5,6,7]),(15,[3,4,0,1,2,5,6,7])]
theorem step8_0C : checkList 5 8 disks (part 5 8 step8_0F) step8_0P=true := by decide +kernel
theorem step8_0 : Good 5 8 disks step8_0F := chunk step8_0C

def step8_1F : List Faces := [[(4,0,3),(3,0,5),(5,0,1),(5,1,6),(6,1,2),(6,2,7),(7,2,3),(7,3,5),(7,5,6)]]
def step8_1P : List Link := [(2,[3,4,0,1,2,5,7,6]),(10,[3,4,0,1,2,5,6,7]),(10,[3,4,0,1,2,5,6,7]),(13,[3,4,0,1,2,5,7,6]),(9,[3,4,0,1,2,5,6,7]),(9,[3,4,0,1,2,5,6,7]),(13,[3,4,0,1,2,5,7,6]),(16,[3,4,0,1,2,5,7,6]),(23,[3,4,0,1,2,5,6,7]),(23,[3,4,0,1,2,5,6,7]),(26,[3,4,0,1,2,5,7,6]),(16,[3,4,0,1,2,5,7,6]),(23,[3,4,0,1,2,5,6,7]),(23,[3,4,0,1,2,5,6,7]),(22,[3,4,0,1,2,5,6,7])]
theorem step8_1C : checkList 5 8 disks (part 5 8 step8_1F) step8_1P=true := by decide +kernel
theorem step8_1 : Good 5 8 disks step8_1F := chunk step8_1C

def step8_2F : List Faces := [[(4,0,3),(3,0,1),(3,1,5),(5,1,6),(6,1,2),(6,2,7),(7,2,3),(7,3,5),(7,5,6)]]
def step8_2P : List Link := [(0,[3,4,0,1,2,5,6,7]),(9,[3,4,0,1,2,5,6,7]),(9,[3,4,0,1,2,5,6,7]),(14,[3,4,0,1,2,5,6,7]),(22,[3,4,0,1,2,5,6,7]),(14,[3,4,0,1,2,5,6,7])]
theorem step8_2C : checkList 5 8 disks (part 5 8 step8_2F) step8_2P=true := by decide +kernel
theorem step8_2 : Good 5 8 disks step8_2F := chunk step8_2C

def step8_3F : List Faces := [[(4,0,3),(3,0,2),(2,0,5),(5,0,6),(6,0,1),(6,1,7),(7,1,2),(7,2,5),(7,5,6)]]
def step8_3P : List Link := [(28,[0,1,2,3,4,5,7,6]),(32,[0,1,2,3,4,5,7,6]),(32,[0,1,2,3,4,5,7,6]),(14,[2,3,4,0,1,5,6,7]),(14,[2,3,4,0,1,5,6,7]),(22,[2,3,4,0,1,5,6,7])]
theorem step8_3C : checkList 5 8 disks (part 5 8 step8_3F) step8_3P=true := by decide +kernel
theorem step8_3 : Good 5 8 disks step8_3F := chunk step8_3C

theorem batch8 : Good 5 8 disks f8 := (combine step8_0 (combine step8_1 (combine step8_2 step8_3)))
#print axioms batch8

end Atlas91.G85
