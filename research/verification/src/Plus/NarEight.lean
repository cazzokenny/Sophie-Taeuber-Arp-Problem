import Plus.NarPlanAlpha
import Plus.NarPlanBeta
import Plus.NarPlanThree
import Plus.NarPlanFour
import Plus.NarPlanFive
import Plus.NarPlanSix
import Plus.NarPlanSeven
import Plus.NarPlanEight
namespace Patch15
open Narrow
set_option maxHeartbeats 1800000

/-- Study 15.03. In the outer part use parallel unit strips. No assertion
    about optimizing the number of different shapes there is needed. -/
theorem local139 {r : Row} (m : r∈rows) : ∃ N, Featured r N := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,witness0⟩
  · exact ⟨_,witness1⟩
  · exact ⟨_,witness2⟩
  · exact ⟨_,witness3⟩
  · exact ⟨_,witness4⟩
  · exact ⟨_,witness5⟩
  · exact ⟨_,witness6⟩
  · exact ⟨_,witness7⟩
end Patch15
