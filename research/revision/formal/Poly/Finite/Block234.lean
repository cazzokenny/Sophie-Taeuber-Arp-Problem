import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok234 : test 234 = true := by decide +kernel
theorem ok235 : test 235 = true := by decide +kernel
theorem ok236 : test 236 = true := by decide +kernel
theorem ok237 : test 237 = true := by decide +kernel
theorem ok238 : test 238 = true := by decide +kernel
theorem ok239 : test 239 = true := by decide +kernel
theorem ok240 : test 240 = true := by decide +kernel
theorem ok241 : test 241 = true := by decide +kernel
theorem ok242 : test 242 = true := by decide +kernel
theorem ok243 : test 243 = true := by decide +kernel
theorem range234 (m : Nat) (l : 234 ≤ m) (h : m < 244) : test m = true := by
  by_cases e234 : m = 234
  · exact e234.symm ▸ ok234
  by_cases e235 : m = 235
  · exact e235.symm ▸ ok235
  by_cases e236 : m = 236
  · exact e236.symm ▸ ok236
  by_cases e237 : m = 237
  · exact e237.symm ▸ ok237
  by_cases e238 : m = 238
  · exact e238.symm ▸ ok238
  by_cases e239 : m = 239
  · exact e239.symm ▸ ok239
  by_cases e240 : m = 240
  · exact e240.symm ▸ ok240
  by_cases e241 : m = 241
  · exact e241.symm ▸ ok241
  by_cases e242 : m = 242
  · exact e242.symm ▸ ok242
  have hlast : m = 243 := by omega
  exact hlast.symm ▸ ok243
end Poly.Lengths
