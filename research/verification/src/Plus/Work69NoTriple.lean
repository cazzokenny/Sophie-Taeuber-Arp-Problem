import Plus.Work69SignZ000
import Plus.Work69SignZ001
import Plus.Work69SignZ010
import Plus.Work69SignZ011
import Plus.Work69SignZ100
import Plus.Work69SignZ101
import Plus.Work69SignZ110
import Plus.Work69SignZ111
namespace Branch69
open Trident
variable {a b c d : Rat}

theorem oriented (g : Path a b c d) (f : Fits 9 a b c d)
    (o : 0≤b+c) : False := by
  by_cases i : a≤0 <;> by_cases j : a+b≤0 <;> by_cases k : d≤0
  · exact branchZ000 g f o (by grind) (by grind) (by grind)
  · exact branchZ001 g f o (by grind) (by grind) (by grind)
  · exact branchZ010 g f o (by grind) (by grind) (by grind)
  · exact branchZ011 g f o (by grind) (by grind) (by grind)
  · exact branchZ100 g f o (by grind) (by grind) (by grind)
  · exact branchZ101 g f o (by grind) (by grind) (by grind)
  · exact branchZ110 g f o (by grind) (by grind) (by grind)
  · exact branchZ111 g f o (by grind) (by grind) (by grind)

/-- A bent three-junction path is impossible under the four outer
area equations. The fifth area and its positivity are consequences. -/
theorem noTriple (g : Path a b c d) (f : Fits 9 a b c d) : False := by
  by_cases o : 0≤b+c
  · exact oriented g f o
  exact oriented g.reverse f.reverse (by grind)

#print axioms noTriple

end Branch69
