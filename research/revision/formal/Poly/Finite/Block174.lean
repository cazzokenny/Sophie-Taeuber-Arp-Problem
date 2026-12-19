import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok174 : test 174 = true := by decide +kernel
theorem ok175 : test 175 = true := by decide +kernel
theorem ok176 : test 176 = true := by decide +kernel
theorem ok177 : test 177 = true := by decide +kernel
theorem ok178 : test 178 = true := by decide +kernel
theorem ok179 : test 179 = true := by decide +kernel
theorem ok180 : test 180 = true := by decide +kernel
theorem ok181 : test 181 = true := by decide +kernel
theorem ok182 : test 182 = true := by decide +kernel
theorem ok183 : test 183 = true := by decide +kernel
theorem range174 (m : Nat) (l : 174 ≤ m) (h : m < 184) : test m = true := by
  by_cases e174 : m = 174
  · exact e174.symm ▸ ok174
  by_cases e175 : m = 175
  · exact e175.symm ▸ ok175
  by_cases e176 : m = 176
  · exact e176.symm ▸ ok176
  by_cases e177 : m = 177
  · exact e177.symm ▸ ok177
  by_cases e178 : m = 178
  · exact e178.symm ▸ ok178
  by_cases e179 : m = 179
  · exact e179.symm ▸ ok179
  by_cases e180 : m = 180
  · exact e180.symm ▸ ok180
  by_cases e181 : m = 181
  · exact e181.symm ▸ ok181
  by_cases e182 : m = 182
  · exact e182.symm ▸ ok182
  have hlast : m = 183 := by omega
  exact hlast.symm ▸ ok183
end Poly.Lengths
