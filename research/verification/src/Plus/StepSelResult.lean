import Plus.StepSelGlobal
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


open Gaps05 Curve05
variable {p n : Nat} {i j : Int}

/-- Order of the kernel of all local obstructions on marked torsors. -/
theorem selmerOrder (k : Parameters p i j) :
    Order (Selmer p i j) (size (p%24) i j) :=
  withComparison (bijective p) k

theorem selmerExact (k : Parameters p i j) (n : Nat) :
    Order (Selmer p i j) n ↔ n=size (p%24) i j :=
  ⟨fun w => w.unique (selmerOrder k),fun e => e.symm ▸ selmerOrder k⟩

/-- The external finite Selmer rank criterion is the only rank assumption. -/
theorem chart (h : IsPrime p) (l : 11≤p) (criterion : FiniteCriterion p (Selmer p)) :
    Conclusions p :=
  conditionalChart h l (bijective p) criterion

/-- The same conditional conclusion consumes only the implication at order eight. -/
theorem chartAtEight (h : IsPrime p) (l : 11≤p)
    (criterion : ∀ i j, Parameters p i j → Order (Selmer p i j) 8 →
      RankAtLeast (left p i) (right p i j) 1) : Conclusions p := by
  have g : Entries05.Eight p := by
    intro i j k e
    exact (positivePoint k).mp ⟨1,by decide,criterion i j k ((selmerExact k 8).mpr e.symm)⟩
  exact ⟨Entries05.planeChart h l g,Entries05.hexChart h l g,Entries05.unresolved⟩

#print axioms selmerExact
#print axioms chart
#print axioms chartAtEight
end Sel05
