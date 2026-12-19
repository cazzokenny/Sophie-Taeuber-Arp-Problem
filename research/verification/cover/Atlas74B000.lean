import Atlas74Data

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G74
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536
def plan0 : List Link := []
theorem ok0 : checkList 4 7 disks (part 4 7 f0) plan0=true := by decide +kernel
theorem batch0 : Good 4 7 disks f0 := chunk ok0
#print axioms batch0

end Atlas91.G74
