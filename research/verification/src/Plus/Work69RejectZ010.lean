import Plus.Work69CutZ010
open Ring65
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem rejectZ010 {w : Five}
    (m : w.legal 9) (u0 : cutZ010 w=true) : False := by
  have r : w∈(orders 9).filter cutZ010 := List.mem_filter.mpr ⟨(orderMem w).mpr m,u0⟩
  rw [show (orders 9).filter cutZ010=[] by decide +kernel] at r
  exact List.not_mem_nil r

end Branch69
