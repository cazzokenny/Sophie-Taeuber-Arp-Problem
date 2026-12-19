import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok124 : test 124 = true := by decide +kernel
theorem ok125 : test 125 = true := by decide +kernel
theorem ok126 : test 126 = true := by decide +kernel
theorem ok127 : test 127 = true := by decide +kernel
theorem ok128 : test 128 = true := by decide +kernel
theorem ok129 : test 129 = true := by decide +kernel
theorem ok130 : test 130 = true := by decide +kernel
theorem ok131 : test 131 = true := by decide +kernel
theorem ok132 : test 132 = true := by decide +kernel
theorem ok133 : test 133 = true := by decide +kernel
theorem range124 (m : Nat) (l : 124 ≤ m) (h : m < 134) : test m = true := by
  by_cases e124 : m = 124
  · exact e124.symm ▸ ok124
  by_cases e125 : m = 125
  · exact e125.symm ▸ ok125
  by_cases e126 : m = 126
  · exact e126.symm ▸ ok126
  by_cases e127 : m = 127
  · exact e127.symm ▸ ok127
  by_cases e128 : m = 128
  · exact e128.symm ▸ ok128
  by_cases e129 : m = 129
  · exact e129.symm ▸ ok129
  by_cases e130 : m = 130
  · exact e130.symm ▸ ok130
  by_cases e131 : m = 131
  · exact e131.symm ▸ ok131
  by_cases e132 : m = 132
  · exact e132.symm ▸ ok132
  have hlast : m = 133 := by omega
  exact hlast.symm ▸ ok133
end Poly.Lengths
