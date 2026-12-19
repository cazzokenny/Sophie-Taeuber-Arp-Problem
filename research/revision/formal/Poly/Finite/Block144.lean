import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok144 : test 144 = true := by decide +kernel
theorem ok145 : test 145 = true := by decide +kernel
theorem ok146 : test 146 = true := by decide +kernel
theorem ok147 : test 147 = true := by decide +kernel
theorem ok148 : test 148 = true := by decide +kernel
theorem ok149 : test 149 = true := by decide +kernel
theorem ok150 : test 150 = true := by decide +kernel
theorem ok151 : test 151 = true := by decide +kernel
theorem ok152 : test 152 = true := by decide +kernel
theorem ok153 : test 153 = true := by decide +kernel
theorem range144 (m : Nat) (l : 144 ≤ m) (h : m < 154) : test m = true := by
  by_cases e144 : m = 144
  · exact e144.symm ▸ ok144
  by_cases e145 : m = 145
  · exact e145.symm ▸ ok145
  by_cases e146 : m = 146
  · exact e146.symm ▸ ok146
  by_cases e147 : m = 147
  · exact e147.symm ▸ ok147
  by_cases e148 : m = 148
  · exact e148.symm ▸ ok148
  by_cases e149 : m = 149
  · exact e149.symm ▸ ok149
  by_cases e150 : m = 150
  · exact e150.symm ▸ ok150
  by_cases e151 : m = 151
  · exact e151.symm ▸ ok151
  by_cases e152 : m = 152
  · exact e152.symm ▸ ok152
  have hlast : m = 153 := by omega
  exact hlast.symm ▸ ok153
end Poly.Lengths
