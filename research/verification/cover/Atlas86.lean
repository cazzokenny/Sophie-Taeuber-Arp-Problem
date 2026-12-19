import Atlas86B000
import Atlas86B001
import Atlas86B002
import Atlas86B003
import Atlas86B004
import Atlas86B005
import Atlas86B006
import Atlas86B007
import Atlas86B008
import Atlas86B009
import Atlas86B010
import Atlas86B011
import Atlas86B012
import Atlas86B013

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G86
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

theorem covers : CoveredList 6 8 disks (active 6 8) := by
  apply source enumerated
  exact (combine (combine (combine batch0 (combine batch1 batch2)) (combine (combine batch3 batch4) (combine batch5 batch6))) (combine (combine batch7 (combine batch8 batch9)) (combine (combine batch10 batch11) (combine batch12 batch13))))
#print axioms covers

end Atlas91.G86
