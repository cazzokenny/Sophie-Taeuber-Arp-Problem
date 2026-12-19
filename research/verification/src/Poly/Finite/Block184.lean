import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok184 : test 184 = true := by decide +kernel
theorem ok185 : test 185 = true := by decide +kernel
theorem ok186 : test 186 = true := by decide +kernel
theorem ok187 : test 187 = true := by decide +kernel
theorem ok188 : test 188 = true := by decide +kernel
theorem ok189 : test 189 = true := by decide +kernel
theorem ok190 : test 190 = true := by decide +kernel
theorem ok191 : test 191 = true := by decide +kernel
theorem ok192 : test 192 = true := by decide +kernel
theorem ok193 : test 193 = true := by decide +kernel
theorem range184 (m : Nat) (l : 184 ≤ m) (h : m < 194) : test m = true := by
  by_cases e184 : m = 184
  · exact e184.symm ▸ ok184
  by_cases e185 : m = 185
  · exact e185.symm ▸ ok185
  by_cases e186 : m = 186
  · exact e186.symm ▸ ok186
  by_cases e187 : m = 187
  · exact e187.symm ▸ ok187
  by_cases e188 : m = 188
  · exact e188.symm ▸ ok188
  by_cases e189 : m = 189
  · exact e189.symm ▸ ok189
  by_cases e190 : m = 190
  · exact e190.symm ▸ ok190
  by_cases e191 : m = 191
  · exact e191.symm ▸ ok191
  by_cases e192 : m = 192
  · exact e192.symm ▸ ok192
  have hlast : m = 193 := by omega
  exact hlast.symm ▸ ok193
end Poly.Lengths
