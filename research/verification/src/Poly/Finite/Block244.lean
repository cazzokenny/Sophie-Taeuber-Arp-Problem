import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok244 : test 244 = true := by decide +kernel
theorem ok245 : test 245 = true := by decide +kernel
theorem ok246 : test 246 = true := by decide +kernel
theorem ok247 : test 247 = true := by decide +kernel
theorem ok248 : test 248 = true := by decide +kernel
theorem ok249 : test 249 = true := by decide +kernel
theorem ok250 : test 250 = true := by decide +kernel
theorem ok251 : test 251 = true := by decide +kernel
theorem ok252 : test 252 = true := by decide +kernel
theorem ok253 : test 253 = true := by decide +kernel
theorem range244 (m : Nat) (l : 244 ≤ m) (h : m < 254) : test m = true := by
  by_cases e244 : m = 244
  · exact e244.symm ▸ ok244
  by_cases e245 : m = 245
  · exact e245.symm ▸ ok245
  by_cases e246 : m = 246
  · exact e246.symm ▸ ok246
  by_cases e247 : m = 247
  · exact e247.symm ▸ ok247
  by_cases e248 : m = 248
  · exact e248.symm ▸ ok248
  by_cases e249 : m = 249
  · exact e249.symm ▸ ok249
  by_cases e250 : m = 250
  · exact e250.symm ▸ ok250
  by_cases e251 : m = 251
  · exact e251.symm ▸ ok251
  by_cases e252 : m = 252
  · exact e252.symm ▸ ok252
  have hlast : m = 253 := by omega
  exact hlast.symm ▸ ok253
end Poly.Lengths
