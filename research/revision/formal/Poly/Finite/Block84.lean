import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok84 : test 84 = true := by decide +kernel
theorem ok85 : test 85 = true := by decide +kernel
theorem ok86 : test 86 = true := by decide +kernel
theorem ok87 : test 87 = true := by decide +kernel
theorem ok88 : test 88 = true := by decide +kernel
theorem ok89 : test 89 = true := by decide +kernel
theorem ok90 : test 90 = true := by decide +kernel
theorem ok91 : test 91 = true := by decide +kernel
theorem ok92 : test 92 = true := by decide +kernel
theorem ok93 : test 93 = true := by decide +kernel
theorem range84 (m : Nat) (l : 84 ≤ m) (h : m < 94) : test m = true := by
  by_cases e84 : m = 84
  · exact e84.symm ▸ ok84
  by_cases e85 : m = 85
  · exact e85.symm ▸ ok85
  by_cases e86 : m = 86
  · exact e86.symm ▸ ok86
  by_cases e87 : m = 87
  · exact e87.symm ▸ ok87
  by_cases e88 : m = 88
  · exact e88.symm ▸ ok88
  by_cases e89 : m = 89
  · exact e89.symm ▸ ok89
  by_cases e90 : m = 90
  · exact e90.symm ▸ ok90
  by_cases e91 : m = 91
  · exact e91.symm ▸ ok91
  by_cases e92 : m = 92
  · exact e92.symm ▸ ok92
  have hlast : m = 93 := by omega
  exact hlast.symm ▸ ok93
end Poly.Lengths
