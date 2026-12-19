import Atlas86Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G86
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

def step11_0F : List Faces := [[(5,0,1),(5,1,6),(6,1,2),(6,2,7),(7,2,3),(7,3,4),(7,4,6),(6,4,5)]]
def step11_0P : List Link := [(2,[5,0,1,2,3,4,6,7]),(16,[5,0,1,2,3,4,6,7]),(16,[5,0,1,2,3,4,6,7]),(43,[1,2,3,4,5,0,6,7]),(43,[1,2,3,4,5,0,6,7]),(39,[1,2,3,4,5,0,6,7]),(12,[5,0,1,2,3,4,6,7]),(12,[5,0,1,2,3,4,6,7]),(39,[1,2,3,4,5,0,6,7]),(20,[5,0,1,2,3,4,6,7]),(29,[5,0,1,2,3,4,6,7]),(29,[5,0,1,2,3,4,6,7]),(52,[1,2,3,4,5,0,6,7]),(52,[1,2,3,4,5,0,6,7]),(25,[4,5,0,1,2,3,6,7]),(20,[5,0,1,2,3,4,6,7]),(29,[5,0,1,2,3,4,6,7]),(29,[5,0,1,2,3,4,6,7]),(52,[1,2,3,4,5,0,6,7]),(52,[1,2,3,4,5,0,6,7]),(49,[2,3,4,5,0,1,6,7])]
theorem step11_0C : checkList 6 8 disks (part 6 8 step11_0F) step11_0P=true := by decide +kernel
theorem step11_0 : Good 6 8 disks step11_0F := chunk step11_0C

def step11_1F : List Faces := [[(5,0,1),(5,1,6),(6,1,2),(6,2,7),(7,2,3),(7,3,5),(5,3,4),(7,5,6)]]
def step11_1P : List Link := [(4,[5,0,1,2,3,4,6,7]),(14,[5,0,1,2,3,4,6,7]),(14,[5,0,1,2,3,4,6,7]),(41,[5,0,1,2,3,4,7,6]),(27,[5,0,1,2,3,4,6,7]),(27,[5,0,1,2,3,4,6,7]),(41,[5,0,1,2,3,4,7,6]),(27,[5,0,1,2,3,4,6,7]),(27,[5,0,1,2,3,4,6,7])]
theorem step11_1C : checkList 6 8 disks (part 6 8 step11_1F) step11_1P=true := by decide +kernel
theorem step11_1 : Good 6 8 disks step11_1F := chunk step11_1C

def step11_2F : List Faces := [[(5,0,1),(5,1,6),(6,1,2),(6,2,7),(7,2,4),(4,2,3),(7,4,5),(7,5,6)]]
def step11_2P : List Link := [(6,[2,3,4,5,0,1,7,6]),(15,[5,0,1,2,3,4,6,7]),(15,[5,0,1,2,3,4,6,7]),(15,[2,3,4,5,0,1,7,6]),(28,[2,3,4,5,0,1,7,6]),(28,[2,3,4,5,0,1,7,6]),(15,[2,3,4,5,0,1,7,6]),(28,[2,3,4,5,0,1,7,6]),(28,[2,3,4,5,0,1,7,6])]
theorem step11_2C : checkList 6 8 disks (part 6 8 step11_2F) step11_2P=true := by decide +kernel
theorem step11_2 : Good 6 8 disks step11_2F := chunk step11_2C

def step11_3F : List Faces := [[(5,0,1),(5,1,6),(6,1,2),(6,2,3),(6,3,7),(7,3,4),(7,4,5),(7,5,6)]]
def step11_3P : List Link := [(3,[5,0,1,2,3,4,6,7]),(13,[5,0,1,2,3,4,6,7]),(13,[5,0,1,2,3,4,6,7]),(17,[5,0,1,2,3,4,6,7]),(17,[5,0,1,2,3,4,6,7]),(18,[5,0,1,2,3,4,6,7]),(11,[5,0,1,2,3,4,6,7]),(11,[5,0,1,2,3,4,6,7]),(18,[5,0,1,2,3,4,6,7]),(21,[5,0,1,2,3,4,6,7]),(26,[5,0,1,2,3,4,6,7]),(26,[5,0,1,2,3,4,6,7]),(30,[5,0,1,2,3,4,6,7]),(30,[5,0,1,2,3,4,6,7]),(31,[5,0,1,2,3,4,6,7]),(21,[5,0,1,2,3,4,6,7]),(26,[5,0,1,2,3,4,6,7]),(26,[5,0,1,2,3,4,6,7]),(30,[5,0,1,2,3,4,6,7]),(30,[5,0,1,2,3,4,6,7]),(25,[5,0,1,2,3,4,6,7])]
theorem step11_3C : checkList 6 8 disks (part 6 8 step11_3F) step11_3P=true := by decide +kernel
theorem step11_3 : Good 6 8 disks step11_3F := chunk step11_3C

def step11_4F : List Faces := [[(5,0,1),(5,1,6),(6,1,3),(3,1,2),(6,3,7),(7,3,4),(7,4,5),(7,5,6)]]
def step11_4P : List Link := [(7,[5,0,1,2,3,4,6,7]),(17,[5,0,1,2,3,4,6,7]),(17,[5,0,1,2,3,4,6,7]),(44,[3,4,5,0,1,2,6,7]),(30,[5,0,1,2,3,4,6,7]),(30,[5,0,1,2,3,4,6,7]),(44,[3,4,5,0,1,2,6,7]),(30,[5,0,1,2,3,4,6,7]),(30,[5,0,1,2,3,4,6,7])]
theorem step11_4C : checkList 6 8 disks (part 6 8 step11_4F) step11_4P=true := by decide +kernel
theorem step11_4 : Good 6 8 disks step11_4F := chunk step11_4C

def step11_5F : List Faces := [[(5,0,1),(5,1,2),(5,2,6),(6,2,7),(7,2,3),(7,3,4),(7,4,6),(6,4,5)]]
def step11_5P : List Link := [(1,[5,0,1,2,3,4,6,7]),(12,[5,0,1,2,3,4,6,7]),(12,[5,0,1,2,3,4,6,7]),(45,[2,3,4,5,0,1,6,7]),(49,[2,3,4,5,0,1,6,7]),(45,[2,3,4,5,0,1,6,7])]
theorem step11_5C : checkList 6 8 disks (part 6 8 step11_5F) step11_5P=true := by decide +kernel
theorem step11_5 : Good 6 8 disks step11_5F := chunk step11_5C

def step11_6F : List Faces := [[(5,0,1),(5,1,2),(5,2,6),(6,2,3),(6,3,7),(7,3,4),(7,4,5),(7,5,6)]]
def step11_6P : List Link := [(0,[5,0,1,2,3,4,6,7]),(11,[5,0,1,2,3,4,6,7]),(11,[5,0,1,2,3,4,6,7]),(19,[5,0,1,2,3,4,6,7]),(25,[5,0,1,2,3,4,6,7]),(19,[5,0,1,2,3,4,6,7])]
theorem step11_6C : checkList 6 8 disks (part 6 8 step11_6F) step11_6P=true := by decide +kernel
theorem step11_6 : Good 6 8 disks step11_6F := chunk step11_6C

def step11_7F : List Faces := [[(5,0,1),(5,1,4),(4,1,6),(6,1,7),(7,1,2),(7,2,3),(7,3,6),(6,3,4)]]
def step11_7P : List Link := [(33,[1,2,3,4,5,0,6,7]),(38,[1,2,3,4,5,0,6,7]),(38,[1,2,3,4,5,0,6,7]),(45,[1,2,3,4,5,0,6,7]),(45,[1,2,3,4,5,0,6,7]),(49,[1,2,3,4,5,0,6,7])]
theorem step11_7C : checkList 6 8 disks (part 6 8 step11_7F) step11_7P=true := by decide +kernel
theorem step11_7 : Good 6 8 disks step11_7F := chunk step11_7C

def step11_8F : List Faces := [[(5,0,1),(5,1,4),(4,1,6),(6,1,2),(6,2,7),(7,2,3),(7,3,4),(7,4,6)]]
def step11_8P : List Link := [(34,[1,2,3,4,5,0,6,7]),(39,[1,2,3,4,5,0,6,7]),(39,[1,2,3,4,5,0,6,7]),(19,[4,5,0,1,2,3,6,7]),(19,[4,5,0,1,2,3,6,7]),(25,[4,5,0,1,2,3,6,7])]
theorem step11_8C : checkList 6 8 disks (part 6 8 step11_8F) step11_8P=true := by decide +kernel
theorem step11_8 : Good 6 8 disks step11_8F := chunk step11_8C

def step11_9F : List Faces := [[(5,0,2),(2,0,1),(5,2,6),(6,2,7),(7,2,3),(7,3,4),(7,4,6),(6,4,5)]]
def step11_9P : List Link := [(33,[2,3,4,5,0,1,6,7]),(38,[2,3,4,5,0,1,6,7]),(45,[2,3,4,5,0,1,6,7]),(45,[2,3,4,5,0,1,6,7]),(38,[2,3,4,5,0,1,6,7]),(49,[2,3,4,5,0,1,6,7])]
theorem step11_9C : checkList 6 8 disks (part 6 8 step11_9F) step11_9P=true := by decide +kernel
theorem step11_9 : Good 6 8 disks step11_9F := chunk step11_9C

def step11_10F : List Faces := [[(5,0,2),(2,0,1),(5,2,6),(6,2,3),(6,3,7),(7,3,4),(7,4,5),(7,5,6)]]
def step11_10P : List Link := [(34,[2,3,4,5,0,1,6,7]),(39,[2,3,4,5,0,1,6,7]),(19,[5,0,1,2,3,4,6,7]),(19,[5,0,1,2,3,4,6,7]),(39,[2,3,4,5,0,1,6,7]),(25,[5,0,1,2,3,4,6,7])]
theorem step11_10C : checkList 6 8 disks (part 6 8 step11_10F) step11_10P=true := by decide +kernel
theorem step11_10 : Good 6 8 disks step11_10F := chunk step11_10C

def step11_11F : List Faces := [[(5,0,3),(3,0,6),(6,0,7),(7,0,1),(7,1,2),(7,2,6),(6,2,3),(5,3,4)]]
def step11_11P : List Link := [(1,[3,4,5,0,1,2,6,7]),(45,[0,1,2,3,4,5,6,7]),(12,[3,4,5,0,1,2,6,7]),(12,[3,4,5,0,1,2,6,7]),(45,[0,1,2,3,4,5,6,7]),(49,[0,1,2,3,4,5,6,7])]
theorem step11_11C : checkList 6 8 disks (part 6 8 step11_11F) step11_11P=true := by decide +kernel
theorem step11_11 : Good 6 8 disks step11_11F := chunk step11_11C

def step11_12F : List Faces := [[(5,0,3),(3,0,6),(6,0,1),(6,1,7),(7,1,2),(7,2,3),(7,3,6),(5,3,4)]]
def step11_12P : List Link := [(0,[3,4,5,0,1,2,6,7]),(19,[3,4,5,0,1,2,6,7]),(11,[3,4,5,0,1,2,6,7]),(11,[3,4,5,0,1,2,6,7]),(19,[3,4,5,0,1,2,6,7]),(25,[3,4,5,0,1,2,6,7])]
theorem step11_12C : checkList 6 8 disks (part 6 8 step11_12F) step11_12P=true := by decide +kernel
theorem step11_12 : Good 6 8 disks step11_12F := chunk step11_12C

theorem batch11 : Good 6 8 disks f11 := (combine step11_0 (combine step11_1 (combine step11_2 (combine step11_3 (combine step11_4 (combine step11_5 (combine step11_6 (combine step11_7 (combine step11_8 (combine step11_9 (combine step11_10 (combine step11_11 step11_12))))))))))))
#print axioms batch11

end Atlas91.G86
