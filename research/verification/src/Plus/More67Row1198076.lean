import Plus.More67Trace
import Plus.More67Early
import Plus.More67YQ1198076_1
import Plus.More67YQ1198076_2
import Plus.More67YQ1198076_3
namespace More67
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

theorem family1198076 : Family 1198076 := by
  intro c l r
  rcases (show c=1 ∨ c=2 ∨ c=3 by omega) with rfl|rfl|rfl
  · exact certified valid1198076_1 computed1198076_1
  · exact certified valid1198076_2 computed1198076_2
  · exact certified valid1198076_3 computed1198076_3

theorem clear1198076_1198073 : Safe 1198076 1198073 :=
  safe (r:=1) (q:=0) family1198076 (by decide) (by decide) (by decide)
    short1198076_1198073_Y short1198076_1198073_B (by unfold Middle;decide +kernel)

theorem clear1198076_1198074 : Safe 1198076 1198074 :=
  safe (r:=21) (q:=1198033) family1198076 (by decide) (by decide) (by decide)
    short1198076_1198074_Y short1198076_1198074_B (by unfold Middle;decide +kernel)

theorem clear1198076_1198075 : Safe 1198076 1198075 :=
  safe (r:=1) (q:=0) family1198076 (by decide) (by decide) (by decide)
    short1198076_1198075_Y short1198076_1198075_B (by unfold Middle;decide +kernel)

theorem row1198076 : Complete 1198076 :=
  ⟨clear1198076_1198073,clear1198076_1198074,clear1198076_1198075⟩
end More67
