import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok134 : test 134 = true := by decide +kernel
theorem ok135 : test 135 = true := by decide +kernel
theorem ok136 : test 136 = true := by decide +kernel
theorem ok137 : test 137 = true := by decide +kernel
theorem ok138 : test 138 = true := by decide +kernel
theorem ok139 : test 139 = true := by decide +kernel
theorem ok140 : test 140 = true := by decide +kernel
theorem ok141 : test 141 = true := by decide +kernel
theorem ok142 : test 142 = true := by decide +kernel
theorem ok143 : test 143 = true := by decide +kernel
theorem range134 (m : Nat) (l : 134 ≤ m) (h : m < 144) : test m = true := by
  by_cases e134 : m = 134
  · exact e134.symm ▸ ok134
  by_cases e135 : m = 135
  · exact e135.symm ▸ ok135
  by_cases e136 : m = 136
  · exact e136.symm ▸ ok136
  by_cases e137 : m = 137
  · exact e137.symm ▸ ok137
  by_cases e138 : m = 138
  · exact e138.symm ▸ ok138
  by_cases e139 : m = 139
  · exact e139.symm ▸ ok139
  by_cases e140 : m = 140
  · exact e140.symm ▸ ok140
  by_cases e141 : m = 141
  · exact e141.symm ▸ ok141
  by_cases e142 : m = 142
  · exact e142.symm ▸ ok142
  have hlast : m = 143 := by omega
  exact hlast.symm ▸ ok143
end Poly.Lengths
