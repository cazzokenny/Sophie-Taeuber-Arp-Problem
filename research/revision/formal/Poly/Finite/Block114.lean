import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok114 : test 114 = true := by decide +kernel
theorem ok115 : test 115 = true := by decide +kernel
theorem ok116 : test 116 = true := by decide +kernel
theorem ok117 : test 117 = true := by decide +kernel
theorem ok118 : test 118 = true := by decide +kernel
theorem ok119 : test 119 = true := by decide +kernel
theorem ok120 : test 120 = true := by decide +kernel
theorem ok121 : test 121 = true := by decide +kernel
theorem ok122 : test 122 = true := by decide +kernel
theorem ok123 : test 123 = true := by decide +kernel
theorem range114 (m : Nat) (l : 114 ≤ m) (h : m < 124) : test m = true := by
  by_cases e114 : m = 114
  · exact e114.symm ▸ ok114
  by_cases e115 : m = 115
  · exact e115.symm ▸ ok115
  by_cases e116 : m = 116
  · exact e116.symm ▸ ok116
  by_cases e117 : m = 117
  · exact e117.symm ▸ ok117
  by_cases e118 : m = 118
  · exact e118.symm ▸ ok118
  by_cases e119 : m = 119
  · exact e119.symm ▸ ok119
  by_cases e120 : m = 120
  · exact e120.symm ▸ ok120
  by_cases e121 : m = 121
  · exact e121.symm ▸ ok121
  by_cases e122 : m = 122
  · exact e122.symm ▸ ok122
  have hlast : m = 123 := by omega
  exact hlast.symm ▸ ok123
end Poly.Lengths
