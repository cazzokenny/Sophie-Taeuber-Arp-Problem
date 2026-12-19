import Plus.More67Trace
import Plus.More67Early
import Plus.More67YQ716677_1
import Plus.More67YQ716677_2
import Plus.More67YQ716677_3
namespace More67
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

theorem family716677 : Family 716677 := by
  intro c l r
  rcases (show c=1 ∨ c=2 ∨ c=3 by omega) with rfl|rfl|rfl
  · exact certified valid716677_1 computed716677_1
  · exact certified valid716677_2 computed716677_2
  · exact certified valid716677_3 computed716677_3

theorem clear716677_716674 : Safe 716677 716674 :=
  safe (r:=113) (q:=716449) family716677 (by decide) (by decide) (by decide)
    short716677_716674_Y short716677_716674_B (by unfold Middle;decide +kernel)

theorem clear716677_716675 : Safe 716677 716675 :=
  safe (r:=1) (q:=0) family716677 (by decide) (by decide) (by decide)
    short716677_716675_Y short716677_716675_B (by unfold Middle;decide +kernel)

theorem clear716677_716676 : Safe 716677 716676 :=
  safe (r:=114) (q:=716449) family716677 (by decide) (by decide) (by decide)
    short716677_716676_Y short716677_716676_B (by unfold Middle;decide +kernel)

theorem row716677 : Complete 716677 :=
  ⟨clear716677_716674,clear716677_716675,clear716677_716676⟩
end More67
