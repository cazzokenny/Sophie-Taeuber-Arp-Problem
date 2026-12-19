import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok74 : test 74 = true := by decide +kernel
theorem ok75 : test 75 = true := by decide +kernel
theorem ok76 : test 76 = true := by decide +kernel
theorem ok77 : test 77 = true := by decide +kernel
theorem ok78 : test 78 = true := by decide +kernel
theorem ok79 : test 79 = true := by decide +kernel
theorem ok80 : test 80 = true := by decide +kernel
theorem ok81 : test 81 = true := by decide +kernel
theorem ok82 : test 82 = true := by decide +kernel
theorem ok83 : test 83 = true := by decide +kernel
theorem range74 (m : Nat) (l : 74 ≤ m) (h : m < 84) : test m = true := by
  by_cases e74 : m = 74
  · exact e74.symm ▸ ok74
  by_cases e75 : m = 75
  · exact e75.symm ▸ ok75
  by_cases e76 : m = 76
  · exact e76.symm ▸ ok76
  by_cases e77 : m = 77
  · exact e77.symm ▸ ok77
  by_cases e78 : m = 78
  · exact e78.symm ▸ ok78
  by_cases e79 : m = 79
  · exact e79.symm ▸ ok79
  by_cases e80 : m = 80
  · exact e80.symm ▸ ok80
  by_cases e81 : m = 81
  · exact e81.symm ▸ ok81
  by_cases e82 : m = 82
  · exact e82.symm ▸ ok82
  have hlast : m = 83 := by omega
  exact hlast.symm ▸ ok83
end Poly.Lengths
