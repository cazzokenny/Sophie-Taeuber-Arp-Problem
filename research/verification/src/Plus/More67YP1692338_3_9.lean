import Plus.More67Count
namespace More67
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
def lots1692338_3_9 : List Lot := [
  ⟨192,3000,6361,12,1,[6361]⟩,
  ⟨192,2499,5717,12,1,[5717]⟩,
  ⟨192,2082,4339,12,2,[4919, 4339]⟩,
  ⟨192,1734,4127,12,1,[4127]⟩,
  ⟨192,1734,3917,11,1,[3917]⟩,
  ⟨231,1444,3467,11,1,[3467]⟩,
  ⟨192,1444,3169,11,3,[3331, 3217, 3169]⟩,
  ⟨192,1203,2729,11,1,[2729]⟩]
theorem cert1692338_3_9 : approved 846167 3 2729 6661 lots1692338_3_9=true := by decide +kernel
end More67
