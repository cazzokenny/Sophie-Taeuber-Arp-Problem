import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok34 : test 34 = true := by decide +kernel
theorem ok35 : test 35 = true := by decide +kernel
theorem ok36 : test 36 = true := by decide +kernel
theorem ok37 : test 37 = true := by decide +kernel
theorem ok38 : test 38 = true := by decide +kernel
theorem ok39 : test 39 = true := by decide +kernel
theorem ok40 : test 40 = true := by decide +kernel
theorem ok41 : test 41 = true := by decide +kernel
theorem ok42 : test 42 = true := by decide +kernel
theorem ok43 : test 43 = true := by decide +kernel
theorem range34 (m : Nat) (l : 34 ≤ m) (h : m < 44) : test m = true := by
  by_cases e34 : m = 34
  · exact e34.symm ▸ ok34
  by_cases e35 : m = 35
  · exact e35.symm ▸ ok35
  by_cases e36 : m = 36
  · exact e36.symm ▸ ok36
  by_cases e37 : m = 37
  · exact e37.symm ▸ ok37
  by_cases e38 : m = 38
  · exact e38.symm ▸ ok38
  by_cases e39 : m = 39
  · exact e39.symm ▸ ok39
  by_cases e40 : m = 40
  · exact e40.symm ▸ ok40
  by_cases e41 : m = 41
  · exact e41.symm ▸ ok41
  by_cases e42 : m = 42
  · exact e42.symm ▸ ok42
  have hlast : m = 43 := by omega
  exact hlast.symm ▸ ok43
end Poly.Lengths
