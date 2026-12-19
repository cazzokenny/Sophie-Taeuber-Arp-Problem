import Atlas84B000
import Atlas84B001
import Atlas84B002
import Atlas84B003
import Atlas84B004
import Atlas84B005
import Atlas84B006
import Atlas84B007
import Atlas84B008
import Atlas84B009
import Atlas84B010
import Atlas84B011

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G84
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

theorem covers : CoveredList 4 8 disks (active 4 8) := by
  apply source enumerated
  exact (combine (combine (combine batch0 (combine batch1 batch2)) (combine batch3 (combine batch4 batch5))) (combine (combine batch6 (combine batch7 batch8)) (combine batch9 (combine batch10 batch11))))
#print axioms covers

end Atlas91.G84
