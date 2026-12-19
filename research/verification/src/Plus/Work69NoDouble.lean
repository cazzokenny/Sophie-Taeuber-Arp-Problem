import Plus.Work69SignY000
import Plus.Work69SignY100
import Plus.Work69SignY110
import Plus.Work69SignY101
namespace Branch69
open Fork
set_option maxHeartbeats 3000000

/-- There are no two parallel tips and roof of positive integral
weights, with a nonzero fourth region, at denominator nine. -/
theorem noDouble : ¬ Admits 9 := by
  rintro ⟨h,u,v,g,f⟩
  have l := g.hi
  have z := g.sort
  have e := g.gap
  by_cases a : u≤h
  · exact branchY000 g f (by grind) (by grind) (by grind)
  by_cases b : 1≤u
  · exact branchY110 g f (by grind) (by grind) (by grind)
  by_cases d : v≤h
  · exact branchY100 g f (by grind) (by grind) (by grind)
  exact branchY101 g f (by grind) (by grind) (by grind)

#print axioms noDouble

end Branch69
