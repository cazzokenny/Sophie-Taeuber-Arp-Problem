import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok214 : test 214 = true := by decide +kernel
theorem ok215 : test 215 = true := by decide +kernel
theorem ok216 : test 216 = true := by decide +kernel
theorem ok217 : test 217 = true := by decide +kernel
theorem ok218 : test 218 = true := by decide +kernel
theorem ok219 : test 219 = true := by decide +kernel
theorem ok220 : test 220 = true := by decide +kernel
theorem ok221 : test 221 = true := by decide +kernel
theorem ok222 : test 222 = true := by decide +kernel
theorem ok223 : test 223 = true := by decide +kernel
theorem range214 (m : Nat) (l : 214 ≤ m) (h : m < 224) : test m = true := by
  by_cases e214 : m = 214
  · exact e214.symm ▸ ok214
  by_cases e215 : m = 215
  · exact e215.symm ▸ ok215
  by_cases e216 : m = 216
  · exact e216.symm ▸ ok216
  by_cases e217 : m = 217
  · exact e217.symm ▸ ok217
  by_cases e218 : m = 218
  · exact e218.symm ▸ ok218
  by_cases e219 : m = 219
  · exact e219.symm ▸ ok219
  by_cases e220 : m = 220
  · exact e220.symm ▸ ok220
  by_cases e221 : m = 221
  · exact e221.symm ▸ ok221
  by_cases e222 : m = 222
  · exact e222.symm ▸ ok222
  have hlast : m = 223 := by omega
  exact hlast.symm ▸ ok223
end Poly.Lengths
