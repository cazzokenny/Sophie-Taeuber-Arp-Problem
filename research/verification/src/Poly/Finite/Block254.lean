import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok254 : test 254 = true := by decide +kernel
theorem ok255 : test 255 = true := by decide +kernel
theorem ok256 : test 256 = true := by decide +kernel
theorem ok257 : test 257 = true := by decide +kernel
theorem ok258 : test 258 = true := by decide +kernel
theorem ok259 : test 259 = true := by decide +kernel
theorem range254 (m : Nat) (l : 254 ≤ m) (h : m < 260) : test m = true := by
  by_cases e254 : m = 254
  · exact e254.symm ▸ ok254
  by_cases e255 : m = 255
  · exact e255.symm ▸ ok255
  by_cases e256 : m = 256
  · exact e256.symm ▸ ok256
  by_cases e257 : m = 257
  · exact e257.symm ▸ ok257
  by_cases e258 : m = 258
  · exact e258.symm ▸ ok258
  have hlast : m = 259 := by omega
  exact hlast.symm ▸ ok259
end Poly.Lengths
