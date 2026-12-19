import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok64 : test 64 = true := by decide +kernel
theorem ok65 : test 65 = true := by decide +kernel
theorem ok66 : test 66 = true := by decide +kernel
theorem ok67 : test 67 = true := by decide +kernel
theorem ok68 : test 68 = true := by decide +kernel
theorem ok69 : test 69 = true := by decide +kernel
theorem ok70 : test 70 = true := by decide +kernel
theorem ok71 : test 71 = true := by decide +kernel
theorem ok72 : test 72 = true := by decide +kernel
theorem ok73 : test 73 = true := by decide +kernel
theorem range64 (m : Nat) (l : 64 ≤ m) (h : m < 74) : test m = true := by
  by_cases e64 : m = 64
  · exact e64.symm ▸ ok64
  by_cases e65 : m = 65
  · exact e65.symm ▸ ok65
  by_cases e66 : m = 66
  · exact e66.symm ▸ ok66
  by_cases e67 : m = 67
  · exact e67.symm ▸ ok67
  by_cases e68 : m = 68
  · exact e68.symm ▸ ok68
  by_cases e69 : m = 69
  · exact e69.symm ▸ ok69
  by_cases e70 : m = 70
  · exact e70.symm ▸ ok70
  by_cases e71 : m = 71
  · exact e71.symm ▸ ok71
  by_cases e72 : m = 72
  · exact e72.symm ▸ ok72
  have hlast : m = 73 := by omega
  exact hlast.symm ▸ ok73
end Poly.Lengths
