import Plus.Work69CutY100
import Plus.Work69DropY100s2115
import Plus.Work69DropY100s3114
import Plus.Work69DropY100s3123
import Plus.Work69DropY100s3213
import Plus.Work69DropY100s3222
open Ring65
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem rejectY100 {h u v : Rat} {w : Five}
    (e0 : 3*(-h^2+u^2+2*u)=2*w.center)
    (e1 : 3*(-2*h*v+2*v^2+2*v)=2*w.bottom)
    (e2 : 3*(2*h^2-2*h*u+2*h-v^2)=2*w.right)
    (m : w.legal 10) (u0 : cutY100 w=true) : False := by
  have r : w∈(orders 10).filter cutY100 := List.mem_filter.mpr ⟨(orderMem w).mpr m,u0⟩
  rw [show (orders 10).filter cutY100=[⟨2,1,1,5,1⟩,⟨3,1,1,4,1⟩,⟨3,1,2,3,1⟩,⟨3,2,1,3,1⟩,⟨3,2,2,2,1⟩] by decide +kernel] at r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with rfl|rfl|rfl|rfl|rfl
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY100s2115 (h:=h) (u:=u) (v:=v) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY100s3114 (h:=h) (u:=u) (v:=v) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY100s3123 (h:=h) (u:=u) (v:=v) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY100s3213 (h:=h) (u:=u) (v:=v) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY100s3222 (h:=h) (u:=u) (v:=v) <;> grind

end Branch69
