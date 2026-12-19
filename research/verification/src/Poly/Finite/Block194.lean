import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok194 : test 194 = true := by decide +kernel
theorem ok195 : test 195 = true := by decide +kernel
theorem ok196 : test 196 = true := by decide +kernel
theorem ok197 : test 197 = true := by decide +kernel
theorem ok198 : test 198 = true := by decide +kernel
theorem ok199 : test 199 = true := by decide +kernel
theorem ok200 : test 200 = true := by decide +kernel
theorem ok201 : test 201 = true := by decide +kernel
theorem ok202 : test 202 = true := by decide +kernel
theorem ok203 : test 203 = true := by decide +kernel
theorem range194 (m : Nat) (l : 194 ≤ m) (h : m < 204) : test m = true := by
  by_cases e194 : m = 194
  · exact e194.symm ▸ ok194
  by_cases e195 : m = 195
  · exact e195.symm ▸ ok195
  by_cases e196 : m = 196
  · exact e196.symm ▸ ok196
  by_cases e197 : m = 197
  · exact e197.symm ▸ ok197
  by_cases e198 : m = 198
  · exact e198.symm ▸ ok198
  by_cases e199 : m = 199
  · exact e199.symm ▸ ok199
  by_cases e200 : m = 200
  · exact e200.symm ▸ ok200
  by_cases e201 : m = 201
  · exact e201.symm ▸ ok201
  by_cases e202 : m = 202
  · exact e202.symm ▸ ok202
  have hlast : m = 203 := by omega
  exact hlast.symm ▸ ok203
end Poly.Lengths
