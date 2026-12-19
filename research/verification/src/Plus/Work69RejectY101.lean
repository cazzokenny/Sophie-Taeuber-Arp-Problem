import Plus.Work69CutY101
import Plus.Work69DropY101s2214
import Plus.Work69DropY101s3213
open Ring65
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem rejectY101 {h u v : Rat} {w : Five}
    (e0 : 3*(-h^2+u^2+2*u)=2*w.center)
    (e1 : 3*(-h^2+v^2+2*v)=2*w.bottom)
    (e2 : 3*(3*h^2-2*h*u-2*h*v+2*h)=2*w.right)
    (m : w.legal 10) (u0 : cutY101 w=true) : False := by
  have r : w∈(orders 10).filter cutY101 := List.mem_filter.mpr ⟨(orderMem w).mpr m,u0⟩
  rw [show (orders 10).filter cutY101=[⟨2,2,1,4,1⟩,⟨3,2,1,3,1⟩] by decide +kernel] at r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with rfl|rfl
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY101s2214 (h:=h) (u:=u) (v:=v) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY101s3213 (h:=h) (u:=u) (v:=v) <;> grind

end Branch69
