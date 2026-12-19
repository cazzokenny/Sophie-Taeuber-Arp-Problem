import Atlas77Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G77
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536
def plan1 : List Link := [(2,[1,2,3,4,5,6,0]),(4,[5,6,0,1,2,3,4]),(3,[2,3,4,5,6,0,1]),(5,[1,2,3,4,5,6,0]),(4,[1,2,3,4,5,6,0]),(0,[1,2,3,4,5,6,0]),(4,[6,0,1,2,3,4,5]),(3,[3,4,5,6,0,1,2])]
theorem ok1 : checkList 7 7 disks (part 7 7 f1) plan1=true := by decide +kernel
theorem batch1 : Good 7 7 disks f1 := chunk ok1
#print axioms batch1

end Atlas91.G77
