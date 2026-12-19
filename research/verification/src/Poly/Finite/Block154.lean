import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok154 : test 154 = true := by decide +kernel
theorem ok155 : test 155 = true := by decide +kernel
theorem ok156 : test 156 = true := by decide +kernel
theorem ok157 : test 157 = true := by decide +kernel
theorem ok158 : test 158 = true := by decide +kernel
theorem ok159 : test 159 = true := by decide +kernel
theorem ok160 : test 160 = true := by decide +kernel
theorem ok161 : test 161 = true := by decide +kernel
theorem ok162 : test 162 = true := by decide +kernel
theorem ok163 : test 163 = true := by decide +kernel
theorem range154 (m : Nat) (l : 154 ≤ m) (h : m < 164) : test m = true := by
  by_cases e154 : m = 154
  · exact e154.symm ▸ ok154
  by_cases e155 : m = 155
  · exact e155.symm ▸ ok155
  by_cases e156 : m = 156
  · exact e156.symm ▸ ok156
  by_cases e157 : m = 157
  · exact e157.symm ▸ ok157
  by_cases e158 : m = 158
  · exact e158.symm ▸ ok158
  by_cases e159 : m = 159
  · exact e159.symm ▸ ok159
  by_cases e160 : m = 160
  · exact e160.symm ▸ ok160
  by_cases e161 : m = 161
  · exact e161.symm ▸ ok161
  by_cases e162 : m = 162
  · exact e162.symm ▸ ok162
  have hlast : m = 163 := by omega
  exact hlast.symm ▸ ok163
end Poly.Lengths
