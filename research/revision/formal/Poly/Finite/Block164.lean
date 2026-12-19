import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok164 : test 164 = true := by decide +kernel
theorem ok165 : test 165 = true := by decide +kernel
theorem ok166 : test 166 = true := by decide +kernel
theorem ok167 : test 167 = true := by decide +kernel
theorem ok168 : test 168 = true := by decide +kernel
theorem ok169 : test 169 = true := by decide +kernel
theorem ok170 : test 170 = true := by decide +kernel
theorem ok171 : test 171 = true := by decide +kernel
theorem ok172 : test 172 = true := by decide +kernel
theorem ok173 : test 173 = true := by decide +kernel
theorem range164 (m : Nat) (l : 164 ≤ m) (h : m < 174) : test m = true := by
  by_cases e164 : m = 164
  · exact e164.symm ▸ ok164
  by_cases e165 : m = 165
  · exact e165.symm ▸ ok165
  by_cases e166 : m = 166
  · exact e166.symm ▸ ok166
  by_cases e167 : m = 167
  · exact e167.symm ▸ ok167
  by_cases e168 : m = 168
  · exact e168.symm ▸ ok168
  by_cases e169 : m = 169
  · exact e169.symm ▸ ok169
  by_cases e170 : m = 170
  · exact e170.symm ▸ ok170
  by_cases e171 : m = 171
  · exact e171.symm ▸ ok171
  by_cases e172 : m = 172
  · exact e172.symm ▸ ok172
  have hlast : m = 173 := by omega
  exact hlast.symm ▸ ok173
end Poly.Lengths
