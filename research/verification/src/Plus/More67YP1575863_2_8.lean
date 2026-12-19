import Plus.More67Count
namespace More67
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
def lots1575863_2_8 : List Lot := [
  ⟨192,2082,4451,12,1,[4451]⟩]
theorem cert1575863_2_8 : approved 787930 2 4451 5879 lots1575863_2_8=true := by decide +kernel
end More67
