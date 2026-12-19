import Atlas76B000
import Atlas76B001
import Atlas76B002

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G76
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

theorem covers : CoveredList 6 7 disks (active 6 7) := by
  apply source enumerated
  exact (combine batch0 (combine batch1 batch2))
#print axioms covers

end Atlas91.G76
