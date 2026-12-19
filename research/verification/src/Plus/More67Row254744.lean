import Plus.More67Trace
import Plus.More67Early
import Plus.More67YQ254744_1
import Plus.More67YQ254744_2
import Plus.More67YQ254744_3
namespace More67
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

theorem family254744 : Family 254744 := by
  intro c l r
  rcases (show c=1 ∨ c=2 ∨ c=3 by omega) with rfl|rfl|rfl
  · exact certified valid254744_1 computed254744_1
  · exact certified valid254744_2 computed254744_2
  · exact certified valid254744_3 computed254744_3

theorem clear254744_254741 : Safe 254744 254741 :=
  safe (r:=1) (q:=0) family254744 (by decide) (by decide) (by decide)
    short254744_254741_Y short254744_254741_B (by unfold Middle;decide +kernel)

theorem clear254744_254742 : Safe 254744 254742 :=
  safe (r:=183) (q:=254377) family254744 (by decide) (by decide) (by decide)
    short254744_254742_Y short254744_254742_B (by unfold Middle;decide +kernel)

theorem clear254744_254743 : Safe 254744 254743 :=
  safe (r:=1) (q:=0) family254744 (by decide) (by decide) (by decide)
    short254744_254743_Y short254744_254743_B (by unfold Middle;decide +kernel)

theorem row254744 : Complete 254744 :=
  ⟨clear254744_254741,clear254744_254742,clear254744_254743⟩
end More67
