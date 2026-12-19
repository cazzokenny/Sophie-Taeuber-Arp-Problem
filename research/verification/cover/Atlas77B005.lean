import Atlas77Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G77
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536
def plan5 : List Link := [(4,[0,1,2,3,4,5,6]),(0,[0,1,2,3,4,5,6])]
theorem ok5 : checkList 7 7 disks (part 7 7 f5) plan5=true := by decide +kernel
theorem batch5 : Good 7 7 disks f5 := chunk ok5
#print axioms batch5

end Atlas91.G77
