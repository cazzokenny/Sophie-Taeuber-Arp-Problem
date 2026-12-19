import Plus.More67Trace
import Plus.More67Early
import Plus.More67YQ289779_1
import Plus.More67YQ289779_2
import Plus.More67YQ289779_3
namespace More67
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

theorem family289779 : Family 289779 := by
  intro c l r
  rcases (show c=1 ∨ c=2 ∨ c=3 by omega) with rfl|rfl|rfl
  · exact certified valid289779_1 computed289779_1
  · exact certified valid289779_2 computed289779_2
  · exact certified valid289779_3 computed289779_3

theorem clear289779_289776 : Safe 289779 289776 :=
  safe (r:=60) (q:=289657) family289779 (by decide) (by decide) (by decide)
    short289779_289776_Y short289779_289776_B (by unfold Middle;decide +kernel)

theorem clear289779_289777 : Safe 289779 289777 :=
  safe (r:=1) (q:=0) family289779 (by decide) (by decide) (by decide)
    short289779_289777_Y short289779_289777_B (by unfold Middle;decide +kernel)

theorem clear289779_289778 : Safe 289779 289778 :=
  safe (r:=61) (q:=289657) family289779 (by decide) (by decide) (by decide)
    short289779_289778_Y short289779_289778_B (by unfold Middle;decide +kernel)

theorem row289779 : Complete 289779 :=
  ⟨clear289779_289776,clear289779_289777,clear289779_289778⟩
end More67
