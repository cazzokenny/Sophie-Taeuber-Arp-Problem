import Plus.More67Trace
import Plus.More67Early
import Plus.More67YQ833152_1
import Plus.More67YQ833152_2
import Plus.More67YQ833152_3
namespace More67
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

theorem family833152 : Family 833152 := by
  intro c l r
  rcases (show c=1 ∨ c=2 ∨ c=3 by omega) with rfl|rfl|rfl
  · exact certified valid833152_1 computed833152_1
  · exact certified valid833152_2 computed833152_2
  · exact certified valid833152_3 computed833152_3

theorem clear833152_833149 : Safe 833152 833149 :=
  safe (r:=1) (q:=0) family833152 (by decide) (by decide) (by decide)
    short833152_833149_Y short833152_833149_B (by unfold Middle;decide +kernel)

theorem clear833152_833150 : Safe 833152 833150 :=
  safe (r:=91) (q:=832969) family833152 (by decide) (by decide) (by decide)
    short833152_833150_Y short833152_833150_B (by unfold Middle;decide +kernel)

theorem clear833152_833151 : Safe 833152 833151 :=
  safe (r:=1) (q:=0) family833152 (by decide) (by decide) (by decide)
    short833152_833151_Y short833152_833151_B (by unfold Middle;decide +kernel)

theorem row833152 : Complete 833152 :=
  ⟨clear833152_833149,clear833152_833150,clear833152_833151⟩
end More67
