import Atlas87B000
import Atlas87B001
import Atlas87B002
import Atlas87B003
import Atlas87B004
import Atlas87B005
import Atlas87B006
import Atlas87B007
import Atlas87B008
import Atlas87B009
import Atlas87B010
import Atlas87B011
import Atlas87B012
import Atlas87B013
import Atlas87B014
import Atlas87B015
import Atlas87B016
import Atlas87B017
import Atlas87B018
import Atlas87B019
import Atlas87B020
import Atlas87B021
import Atlas87B022
import Atlas87B023
import Atlas87B024
import Atlas87B025
import Atlas87B026
import Atlas87B027
import Atlas87B028

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G87
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

theorem covers : CoveredList 7 8 disks (active 7 8) := by
  apply source enumerated
  exact (combine (combine (combine (combine batch0 (combine batch1 batch2)) (combine (combine batch3 batch4) (combine batch5 batch6))) (combine (combine batch7 (combine batch8 batch9)) (combine (combine batch10 batch11) (combine batch12 batch13)))) (combine (combine (combine batch14 (combine batch15 batch16)) (combine (combine batch17 batch18) (combine batch19 batch20))) (combine (combine (combine batch21 batch22) (combine batch23 batch24)) (combine (combine batch25 batch26) (combine batch27 batch28)))))
#print axioms covers

end Atlas91.G87
