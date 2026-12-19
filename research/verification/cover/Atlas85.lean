import Atlas85B000
import Atlas85B001
import Atlas85B002
import Atlas85B003
import Atlas85B004
import Atlas85B005
import Atlas85B006
import Atlas85B007
import Atlas85B008

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G85
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

theorem covers : CoveredList 5 8 disks (active 5 8) := by
  apply source enumerated
  exact (combine (combine (combine batch0 batch1) (combine batch2 batch3)) (combine (combine batch4 batch5) (combine batch6 (combine batch7 batch8))))
#print axioms covers

end Atlas91.G85
