import Atlas77B000
import Atlas77B001
import Atlas77B002
import Atlas77B003
import Atlas77B004
import Atlas77B005

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G77
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

theorem covers : CoveredList 7 7 disks (active 7 7) := by
  apply source enumerated
  exact (combine (combine batch0 (combine batch1 batch2)) (combine batch3 (combine batch4 batch5)))
#print axioms covers

end Atlas91.G77
