import Plus.Work69CutY000
import Plus.Work69DropY000s1116
import Plus.Work69DropY000s1125
import Plus.Work69DropY000s1134
import Plus.Work69DropY000s2124
import Plus.Work69DropY000s2133
import Plus.Work69DropY000s2223
import Plus.Work69DropY000s3222
open Ring65
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem rejectY000 {h u v : Rat} {w : Five}
    (e0 : 3*(-2*h*u+2*u^2+2*u)=2*w.center)
    (e1 : 3*(-2*h*v+2*v^2+2*v)=2*w.bottom)
    (e2 : 3*(h^2+2*h-u^2-v^2)=2*w.right)
    (m : w.legal 10) (u0 : cutY000 w=true) : False := by
  have r : w∈(orders 10).filter cutY000 := List.mem_filter.mpr ⟨(orderMem w).mpr m,u0⟩
  rw [show (orders 10).filter cutY000=[⟨1,1,1,6,1⟩,⟨1,1,2,5,1⟩,⟨1,1,3,4,1⟩,⟨2,1,2,4,1⟩,⟨2,1,3,3,1⟩,⟨2,2,2,3,1⟩,⟨3,2,2,2,1⟩] by decide +kernel] at r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY000s1116 (h:=h) (u:=u) (v:=v) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY000s1125 (h:=h) (u:=u) (v:=v) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY000s1134 (h:=h) (u:=u) (v:=v) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY000s2124 (h:=h) (u:=u) (v:=v) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY000s2133 (h:=h) (u:=u) (v:=v) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY000s2223 (h:=h) (u:=u) (v:=v) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2
    apply dropY000s3222 (h:=h) (u:=u) (v:=v) <;> grind

end Branch69
