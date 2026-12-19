import Atlas88B000
import Atlas88B001
import Atlas88B002
import Atlas88B003
import Atlas88B004
import Atlas88B005
import Atlas88B006
import Atlas88B007
import Atlas88B008
import Atlas88B009
import Atlas88B010
import Atlas88B011
import Atlas88B012
import Atlas88B013
import Atlas88B014
import Atlas88B015
import Atlas88B016
import Atlas88B017
import Atlas88B018
import Atlas88B019
import Atlas88B020
import Atlas88B021
import Atlas88B022
import Atlas88B023
import Atlas88B024
import Atlas88B025
import Atlas88B026
import Atlas88B027
import Atlas88B028
import Atlas88B029
import Atlas88B030
import Atlas88B031
import Atlas88B032
import Atlas88B033
import Atlas88B034
import Atlas88B035
import Atlas88B036
import Atlas88B037
import Atlas88B038
import Atlas88B039
import Atlas88B040
import Atlas88B041
import Atlas88B042
import Atlas88B043
import Atlas88B044
import Atlas88B045

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G88
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

theorem covers : CoveredList 8 8 disks (active 8 8) := by
  apply source enumerated
  exact (combine (combine (combine (combine (combine batch0 batch1) (combine batch2 (combine batch3 batch4))) (combine (combine batch5 (combine batch6 batch7)) (combine batch8 (combine batch9 batch10)))) (combine (combine (combine batch11 (combine batch12 batch13)) (combine batch14 (combine batch15 batch16))) (combine (combine batch17 (combine batch18 batch19)) (combine batch20 (combine batch21 batch22))))) (combine (combine (combine (combine batch23 batch24) (combine batch25 (combine batch26 batch27))) (combine (combine batch28 (combine batch29 batch30)) (combine batch31 (combine batch32 batch33)))) (combine (combine (combine batch34 (combine batch35 batch36)) (combine batch37 (combine batch38 batch39))) (combine (combine batch40 (combine batch41 batch42)) (combine batch43 (combine batch44 batch45))))))
#print axioms covers

end Atlas91.G88
