import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok224 : test 224 = true := by decide +kernel
theorem ok225 : test 225 = true := by decide +kernel
theorem ok226 : test 226 = true := by decide +kernel
theorem ok227 : test 227 = true := by decide +kernel
theorem ok228 : test 228 = true := by decide +kernel
theorem ok229 : test 229 = true := by decide +kernel
theorem ok230 : test 230 = true := by decide +kernel
theorem ok231 : test 231 = true := by decide +kernel
theorem ok232 : test 232 = true := by decide +kernel
theorem ok233 : test 233 = true := by decide +kernel
theorem range224 (m : Nat) (l : 224 ≤ m) (h : m < 234) : test m = true := by
  by_cases e224 : m = 224
  · exact e224.symm ▸ ok224
  by_cases e225 : m = 225
  · exact e225.symm ▸ ok225
  by_cases e226 : m = 226
  · exact e226.symm ▸ ok226
  by_cases e227 : m = 227
  · exact e227.symm ▸ ok227
  by_cases e228 : m = 228
  · exact e228.symm ▸ ok228
  by_cases e229 : m = 229
  · exact e229.symm ▸ ok229
  by_cases e230 : m = 230
  · exact e230.symm ▸ ok230
  by_cases e231 : m = 231
  · exact e231.symm ▸ ok231
  by_cases e232 : m = 232
  · exact e232.symm ▸ ok232
  have hlast : m = 233 := by omega
  exact hlast.symm ▸ ok233
end Poly.Lengths
