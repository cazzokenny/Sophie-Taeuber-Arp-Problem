import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok44 : test 44 = true := by decide +kernel
theorem ok45 : test 45 = true := by decide +kernel
theorem ok46 : test 46 = true := by decide +kernel
theorem ok47 : test 47 = true := by decide +kernel
theorem ok48 : test 48 = true := by decide +kernel
theorem ok49 : test 49 = true := by decide +kernel
theorem ok50 : test 50 = true := by decide +kernel
theorem ok51 : test 51 = true := by decide +kernel
theorem ok52 : test 52 = true := by decide +kernel
theorem ok53 : test 53 = true := by decide +kernel
theorem range44 (m : Nat) (l : 44 ≤ m) (h : m < 54) : test m = true := by
  by_cases e44 : m = 44
  · exact e44.symm ▸ ok44
  by_cases e45 : m = 45
  · exact e45.symm ▸ ok45
  by_cases e46 : m = 46
  · exact e46.symm ▸ ok46
  by_cases e47 : m = 47
  · exact e47.symm ▸ ok47
  by_cases e48 : m = 48
  · exact e48.symm ▸ ok48
  by_cases e49 : m = 49
  · exact e49.symm ▸ ok49
  by_cases e50 : m = 50
  · exact e50.symm ▸ ok50
  by_cases e51 : m = 51
  · exact e51.symm ▸ ok51
  by_cases e52 : m = 52
  · exact e52.symm ▸ ok52
  have hlast : m = 53 := by omega
  exact hlast.symm ▸ ok53
end Poly.Lengths
