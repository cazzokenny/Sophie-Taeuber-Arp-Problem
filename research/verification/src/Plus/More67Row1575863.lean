import Plus.More67Trace
import Plus.More67Early
import Plus.More67YQ1575863_1
import Plus.More67YQ1575863_2
import Plus.More67YQ1575863_3
namespace More67
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

theorem family1575863 : Family 1575863 := by
  intro c l r
  rcases (show c=1 ∨ c=2 ∨ c=3 by omega) with rfl|rfl|rfl
  · exact certified valid1575863_1 computed1575863_1
  · exact certified valid1575863_2 computed1575863_2
  · exact certified valid1575863_3 computed1575863_3

theorem clear1575863_1575860 : Safe 1575863 1575860 :=
  safe (r:=22) (q:=1575817) family1575863 (by decide) (by decide) (by decide)
    short1575863_1575860_Y short1575863_1575860_B (by unfold Middle;decide +kernel)

theorem clear1575863_1575861 : Safe 1575863 1575861 :=
  safe (r:=1) (q:=0) family1575863 (by decide) (by decide) (by decide)
    short1575863_1575861_Y short1575863_1575861_B (by unfold Middle;decide +kernel)

theorem clear1575863_1575862 : Safe 1575863 1575862 :=
  safe (r:=23) (q:=1575817) family1575863 (by decide) (by decide) (by decide)
    short1575863_1575862_Y short1575863_1575862_B (by unfold Middle;decide +kernel)

theorem row1575863 : Complete 1575863 :=
  ⟨clear1575863_1575860,clear1575863_1575861,clear1575863_1575862⟩
end More67
