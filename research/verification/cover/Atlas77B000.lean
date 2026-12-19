import Atlas77Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G77
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536
def plan0 : List Link := [(0,[6,0,1,2,3,4,5]),(1,[6,0,1,2,3,4,5]),(2,[6,0,1,2,3,4,5]),(3,[6,0,1,2,3,4,5]),(1,[2,3,4,5,6,0,1]),(5,[6,0,1,2,3,4,5]),(2,[3,4,5,6,0,1,2]),(5,[4,5,6,0,1,2,3])]
theorem ok0 : checkList 7 7 disks (part 7 7 f0) plan0=true := by decide +kernel
theorem batch0 : Good 7 7 disks f0 := chunk ok0
#print axioms batch0

end Atlas91.G77
