import Atlas75B000

open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85 Slice91
namespace Atlas91.G75
set_option maxHeartbeats 850000000
set_option maxRecDepth 65536

theorem covers : CoveredList 5 7 disks (active 5 7) := by
  apply source enumerated
  exact batch0
#print axioms covers

end Atlas91.G75
