import Atlas77Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G77
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536
def plan4 : List Link := [(1,[1,2,3,4,5,6,0]),(5,[5,6,0,1,2,3,4]),(2,[2,3,4,5,6,0,1]),(5,[3,4,5,6,0,1,2]),(2,[0,1,2,3,4,5,6]),(4,[4,5,6,0,1,2,3]),(3,[1,2,3,4,5,6,0]),(5,[0,1,2,3,4,5,6])]
theorem ok4 : checkList 7 7 disks (part 7 7 f4) plan4=true := by decide +kernel
theorem batch4 : Good 7 7 disks f4 := chunk ok4
#print axioms batch4

end Atlas91.G77
