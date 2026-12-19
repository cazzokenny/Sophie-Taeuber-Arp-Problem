import Plus.More67Count
namespace More67
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
def lots1657303_3_9 : List Lot := [
  ⟨231,3000,6047,12,2,[6229, 6047]⟩,
  ⟨192,2499,5021,12,2,[5179, 5021]⟩,
  ⟨192,2082,4603,12,4,[4903, 4817, 4789, 4603]⟩]
theorem cert1657303_3_9 : approved 828650 3 4603 6277 lots1657303_3_9=true := by decide +kernel
end More67
