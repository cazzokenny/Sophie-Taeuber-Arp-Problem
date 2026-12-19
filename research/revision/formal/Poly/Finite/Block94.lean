import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok94 : test 94 = true := by decide +kernel
theorem ok95 : test 95 = true := by decide +kernel
theorem ok96 : test 96 = true := by decide +kernel
theorem ok97 : test 97 = true := by decide +kernel
theorem ok98 : test 98 = true := by decide +kernel
theorem ok99 : test 99 = true := by decide +kernel
theorem ok100 : test 100 = true := by decide +kernel
theorem ok101 : test 101 = true := by decide +kernel
theorem ok102 : test 102 = true := by decide +kernel
theorem ok103 : test 103 = true := by decide +kernel
theorem range94 (m : Nat) (l : 94 ≤ m) (h : m < 104) : test m = true := by
  by_cases e94 : m = 94
  · exact e94.symm ▸ ok94
  by_cases e95 : m = 95
  · exact e95.symm ▸ ok95
  by_cases e96 : m = 96
  · exact e96.symm ▸ ok96
  by_cases e97 : m = 97
  · exact e97.symm ▸ ok97
  by_cases e98 : m = 98
  · exact e98.symm ▸ ok98
  by_cases e99 : m = 99
  · exact e99.symm ▸ ok99
  by_cases e100 : m = 100
  · exact e100.symm ▸ ok100
  by_cases e101 : m = 101
  · exact e101.symm ▸ ok101
  by_cases e102 : m = 102
  · exact e102.symm ▸ ok102
  have hlast : m = 103 := by omega
  exact hlast.symm ▸ ok103
end Poly.Lengths
