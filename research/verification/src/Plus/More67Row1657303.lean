import Plus.More67Trace
import Plus.More67Early
import Plus.More67YQ1657303_1
import Plus.More67YQ1657303_2
import Plus.More67YQ1657303_3
namespace More67
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

theorem family1657303 : Family 1657303 := by
  intro c l r
  rcases (show c=1 ∨ c=2 ∨ c=3 by omega) with rfl|rfl|rfl
  · exact certified valid1657303_1 computed1657303_1
  · exact certified valid1657303_2 computed1657303_2
  · exact certified valid1657303_3 computed1657303_3

theorem clear1657303_1657300 : Safe 1657303 1657300 :=
  safe (r:=86) (q:=1657129) family1657303 (by decide) (by decide) (by decide)
    short1657303_1657300_Y short1657303_1657300_B (by unfold Middle;decide +kernel)

theorem clear1657303_1657301 : Safe 1657303 1657301 :=
  safe (r:=1) (q:=0) family1657303 (by decide) (by decide) (by decide)
    short1657303_1657301_Y short1657303_1657301_B (by unfold Middle;decide +kernel)

theorem clear1657303_1657302 : Safe 1657303 1657302 :=
  safe (r:=87) (q:=1657129) family1657303 (by decide) (by decide) (by decide)
    short1657303_1657302_Y short1657303_1657302_B (by unfold Middle;decide +kernel)

theorem row1657303 : Complete 1657303 :=
  ⟨clear1657303_1657300,clear1657303_1657301,clear1657303_1657302⟩
end More67
