import Atlas77Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G77
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536
def plan3 : List Link := [(1,[4,5,6,0,1,2,3]),(2,[4,5,6,0,1,2,3]),(3,[4,5,6,0,1,2,3]),(1,[0,1,2,3,4,5,6]),(0,[5,6,0,1,2,3,4]),(1,[5,6,0,1,2,3,4]),(2,[5,6,0,1,2,3,4]),(3,[5,6,0,1,2,3,4])]
theorem ok3 : checkList 7 7 disks (part 7 7 f3) plan3=true := by decide +kernel
theorem batch3 : Good 7 7 disks f3 := chunk ok3
#print axioms batch3

end Atlas91.G77
