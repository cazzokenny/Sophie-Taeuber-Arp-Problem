import Atlas77Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G77
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536
def plan2 : List Link := [(5,[2,3,4,5,6,0,1]),(4,[2,3,4,5,6,0,1]),(0,[2,3,4,5,6,0,1]),(4,[3,4,5,6,0,1,2]),(0,[3,4,5,6,0,1,2]),(3,[0,1,2,3,4,5,6]),(1,[3,4,5,6,0,1,2]),(0,[4,5,6,0,1,2,3])]
theorem ok2 : checkList 7 7 disks (part 7 7 f2) plan2=true := by decide +kernel
theorem batch2 : Good 7 7 disks f2 := chunk ok2
#print axioms batch2

end Atlas91.G77
