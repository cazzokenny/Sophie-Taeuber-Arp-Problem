import Plus.Work69CutY110
import Plus.Work69DropY110s3222
import Plus.Work69DropY110s4113
import Plus.Work69DropY110s4122
import Plus.Work69DropY110s4212
import Plus.Work69DropY110s5112
import Plus.Work69DropY110s6111
open Ring65
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem rejectY110 {h u v : Rat} {w : Five}
    (e0 : 3*(-h^2+4*u-1)=2*w.center)
    (e1 : 3*(-2*h*v+2*v^2+2*v)=2*w.bottom)
    (e2 : 3*(2*h^2-2*h*u+2*h-v^2)=2*w.right)
    (m : w.legal 10) (u0 : cutY110 w=true) : False := by
  have r : w∈(orders 10).filter cutY110 := List.mem_filter.mpr ⟨(orderMem w).mpr m,u0⟩
  rw [show (orders 10).filter cutY110=[⟨4,1,1,3,1⟩,⟨3,2,2,2,1⟩,⟨4,1,2,2,1⟩,⟨4,2,1,2,1⟩,⟨5,1,1,2,1⟩,⟨6,1,1,1,1⟩] by decide +kernel] at r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY110s4113 (h:=h) (u:=u) (v:=v) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY110s3222 (h:=h) (u:=u) (v:=v) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY110s4122 (h:=h) (u:=u) (v:=v) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY110s4212 (h:=h) (u:=u) (v:=v) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY110s5112 (h:=h) (u:=u) (v:=v) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY110s6111 (h:=h) (u:=u) (v:=v) <;> grind

end Branch69
