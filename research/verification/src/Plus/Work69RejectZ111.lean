import Plus.Work69CutZ111
import Plus.Work69DropZ111s41112
import Plus.Work69DropZ111s41211
import Plus.Work69DropZ111s42111
import Plus.Work69DropZ111s51111
open Ring65
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem rejectZ111 {a b c d : Rat} {w : Five}
    (e0 : 3*(4*a-b^2+2*b+2)=2*w.center)
    (e1 : 3*(-2*a*b-2*a+2*b-c^2+2*c+1)=2*w.bottom)
    (e2 : 3*(2*b*c-2*b+c^2-2*c*d-2*c-d^2+2*d+1)=2*w.right)
    (e3 : 3*(2*c*d-2*c+2*d^2-4*d+2)=2*w.top)
    (m : w.legal 9) (u0 : cutZ111 w=true) : False := by
  have r : w∈(orders 9).filter cutZ111 := List.mem_filter.mpr ⟨(orderMem w).mpr m,u0⟩
  rw [show (orders 9).filter cutZ111=[⟨4,1,1,1,2⟩,⟨4,1,2,1,1⟩,⟨4,2,1,1,1⟩,⟨5,1,1,1,1⟩] by decide +kernel] at r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with rfl|rfl|rfl|rfl
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ111s41112 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ111s41211 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ111s42111 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ111s51111 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind

end Branch69
