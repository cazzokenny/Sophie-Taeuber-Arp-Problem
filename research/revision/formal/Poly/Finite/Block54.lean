import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok54 : test 54 = true := by decide +kernel
theorem ok55 : test 55 = true := by decide +kernel
theorem ok56 : test 56 = true := by decide +kernel
theorem ok57 : test 57 = true := by decide +kernel
theorem ok58 : test 58 = true := by decide +kernel
theorem ok59 : test 59 = true := by decide +kernel
theorem ok60 : test 60 = true := by decide +kernel
theorem ok61 : test 61 = true := by decide +kernel
theorem ok62 : test 62 = true := by decide +kernel
theorem ok63 : test 63 = true := by decide +kernel
theorem range54 (m : Nat) (l : 54 ≤ m) (h : m < 64) : test m = true := by
  by_cases e54 : m = 54
  · exact e54.symm ▸ ok54
  by_cases e55 : m = 55
  · exact e55.symm ▸ ok55
  by_cases e56 : m = 56
  · exact e56.symm ▸ ok56
  by_cases e57 : m = 57
  · exact e57.symm ▸ ok57
  by_cases e58 : m = 58
  · exact e58.symm ▸ ok58
  by_cases e59 : m = 59
  · exact e59.symm ▸ ok59
  by_cases e60 : m = 60
  · exact e60.symm ▸ ok60
  by_cases e61 : m = 61
  · exact e61.symm ▸ ok61
  by_cases e62 : m = 62
  · exact e62.symm ▸ ok62
  have hlast : m = 63 := by omega
  exact hlast.symm ▸ ok63
end Poly.Lengths
