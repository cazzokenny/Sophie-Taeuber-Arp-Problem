import Plus.TransferReduce
open Contact hiding side cost
open Rect Two20
namespace Transfer19
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n j : Nat} {x y z a b h w : Rat}
  {xs ys zs us vs : List Box} {e v : Box}


open Thin.Cert
set_option maxRecDepth 16000

theorem prime3769 : Poly.IsPrime 3769 := by
  have a : (List.range 3769).all (fun i => decide (i≤1 ∨ 3769%i≠0)) = true := by decide +kernel
  refine ⟨by decide,?_⟩
  intro i l k
  have := List.all_eq_true.mp a i (List.mem_range.mpr k)
  simp at this;omega

theorem prime128147 : Poly.IsPrime 128147 :=
  certify _ _ 97923 prime3769 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem prime394692761 : Poly.IsPrime 394692761 :=
  certify _ _ 351769209 prime128147 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem primeL : Poly.IsPrime 39996585628697 :=
  certify _ _ 38657945442818 prime394692761 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)

theorem gap : 39996585628697+68=39996585628765 ∧
    39996585628765/2<39996585628697 ∧ 39996585628697<39996585628765 := by decide

/-- The Section 11 implication. Widths are distinct within the input
tiling. The construction proves distinctness across both output lists. -/
theorem transferP (l : 2≤n) (r : n≤39996585628697)
    (sz : xs.length=n) (v : valid xs) (a : equal n xs) (f : covers xs)
    (d : xs.Pairwise (fun e t => e.w≠t.w)) :
    Join20.Squares 39996585628765 ∧ Border19.PairPerfect 119989756886297 39996585628765 := by
  have h : Join20.Squares 39996585628765 :=
    transfer ⟨primeL,by decide⟩ ⟨l,sz,v,a,integration f,d⟩ r (by decide) (by decide)
  exact ⟨h,Pinned19.criterionP.2.mpr h⟩

theorem exclusion (h : ¬Border19.PairPerfect 119989756886297 39996585628765)
    (l : 2≤n) (sz : xs.length=n) (v : valid xs) (a : equal n xs) (f : covers xs)
    (d : xs.Pairwise (fun e t => e.w≠t.w)) : 39996585628697<n := by
  by_cases b : n≤39996585628697
  · exact False.elim (h (transferP l b sz v a f d).2)
  omega

end Transfer19
