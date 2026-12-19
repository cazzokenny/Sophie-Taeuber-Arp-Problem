import Poly.Lengths
namespace Poly.Lengths
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
theorem ok104 : test 104 = true := by decide +kernel
theorem ok105 : test 105 = true := by decide +kernel
theorem ok106 : test 106 = true := by decide +kernel
theorem ok107 : test 107 = true := by decide +kernel
theorem ok108 : test 108 = true := by decide +kernel
theorem ok109 : test 109 = true := by decide +kernel
theorem ok110 : test 110 = true := by decide +kernel
theorem ok111 : test 111 = true := by decide +kernel
theorem ok112 : test 112 = true := by decide +kernel
theorem ok113 : test 113 = true := by decide +kernel
theorem range104 (m : Nat) (l : 104 ≤ m) (h : m < 114) : test m = true := by
  by_cases e104 : m = 104
  · exact e104.symm ▸ ok104
  by_cases e105 : m = 105
  · exact e105.symm ▸ ok105
  by_cases e106 : m = 106
  · exact e106.symm ▸ ok106
  by_cases e107 : m = 107
  · exact e107.symm ▸ ok107
  by_cases e108 : m = 108
  · exact e108.symm ▸ ok108
  by_cases e109 : m = 109
  · exact e109.symm ▸ ok109
  by_cases e110 : m = 110
  · exact e110.symm ▸ ok110
  by_cases e111 : m = 111
  · exact e111.symm ▸ ok111
  by_cases e112 : m = 112
  · exact e112.symm ▸ ok112
  have hlast : m = 113 := by omega
  exact hlast.symm ▸ ok113
end Poly.Lengths
