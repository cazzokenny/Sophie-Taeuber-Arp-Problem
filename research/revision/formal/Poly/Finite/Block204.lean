import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok204 : test 204 = true := by decide +kernel
theorem ok205 : test 205 = true := by decide +kernel
theorem ok206 : test 206 = true := by decide +kernel
theorem ok207 : test 207 = true := by decide +kernel
theorem ok208 : test 208 = true := by decide +kernel
theorem ok209 : test 209 = true := by decide +kernel
theorem ok210 : test 210 = true := by decide +kernel
theorem ok211 : test 211 = true := by decide +kernel
theorem ok212 : test 212 = true := by decide +kernel
theorem ok213 : test 213 = true := by decide +kernel
theorem range204 (m : Nat) (l : 204 ≤ m) (h : m < 214) : test m = true := by
  by_cases e204 : m = 204
  · exact e204.symm ▸ ok204
  by_cases e205 : m = 205
  · exact e205.symm ▸ ok205
  by_cases e206 : m = 206
  · exact e206.symm ▸ ok206
  by_cases e207 : m = 207
  · exact e207.symm ▸ ok207
  by_cases e208 : m = 208
  · exact e208.symm ▸ ok208
  by_cases e209 : m = 209
  · exact e209.symm ▸ ok209
  by_cases e210 : m = 210
  · exact e210.symm ▸ ok210
  by_cases e211 : m = 211
  · exact e211.symm ▸ ok211
  by_cases e212 : m = 212
  · exact e212.symm ▸ ok212
  have hlast : m = 213 := by omega
  exact hlast.symm ▸ ok213
end Poly.Lengths
