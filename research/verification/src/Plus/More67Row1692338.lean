import Plus.More67Trace
import Plus.More67Early
import Plus.More67YQ1692338_1
import Plus.More67YQ1692338_2
import Plus.More67YQ1692338_3
namespace More67
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

theorem family1692338 : Family 1692338 := by
  intro c l r
  rcases (show c=1 ∨ c=2 ∨ c=3 by omega) with rfl|rfl|rfl
  · exact certified valid1692338_1 computed1692338_1
  · exact certified valid1692338_2 computed1692338_2
  · exact certified valid1692338_3 computed1692338_3

theorem clear1692338_1692335 : Safe 1692338 1692335 :=
  safe (r:=1) (q:=0) family1692338 (by decide) (by decide) (by decide)
    short1692338_1692335_Y short1692338_1692335_B (by unfold Middle;decide +kernel)

theorem clear1692338_1692336 : Safe 1692338 1692336 :=
  safe (r:=48) (q:=1692241) family1692338 (by decide) (by decide) (by decide)
    short1692338_1692336_Y short1692338_1692336_B (by unfold Middle;decide +kernel)

theorem clear1692338_1692337 : Safe 1692338 1692337 :=
  safe (r:=1) (q:=0) family1692338 (by decide) (by decide) (by decide)
    short1692338_1692337_Y short1692338_1692337_B (by unfold Middle;decide +kernel)

theorem row1692338 : Complete 1692338 :=
  ⟨clear1692338_1692335,clear1692338_1692336,clear1692338_1692337⟩
end More67
