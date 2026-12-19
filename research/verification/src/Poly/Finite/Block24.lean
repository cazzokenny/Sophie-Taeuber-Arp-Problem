import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok24 : test 24 = true := by decide +kernel
theorem ok25 : test 25 = true := by decide +kernel
theorem ok26 : test 26 = true := by decide +kernel
theorem ok27 : test 27 = true := by decide +kernel
theorem ok28 : test 28 = true := by decide +kernel
theorem ok29 : test 29 = true := by decide +kernel
theorem ok30 : test 30 = true := by decide +kernel
theorem ok31 : test 31 = true := by decide +kernel
theorem ok32 : test 32 = true := by decide +kernel
theorem ok33 : test 33 = true := by decide +kernel
theorem range24 (m : Nat) (l : 24 ≤ m) (h : m < 34) : test m = true := by
  by_cases e24 : m = 24
  · exact e24.symm ▸ ok24
  by_cases e25 : m = 25
  · exact e25.symm ▸ ok25
  by_cases e26 : m = 26
  · exact e26.symm ▸ ok26
  by_cases e27 : m = 27
  · exact e27.symm ▸ ok27
  by_cases e28 : m = 28
  · exact e28.symm ▸ ok28
  by_cases e29 : m = 29
  · exact e29.symm ▸ ok29
  by_cases e30 : m = 30
  · exact e30.symm ▸ ok30
  by_cases e31 : m = 31
  · exact e31.symm ▸ ok31
  by_cases e32 : m = 32
  · exact e32.symm ▸ ok32
  have hlast : m = 33 := by omega
  exact hlast.symm ▸ ok33
end Poly.Lengths
