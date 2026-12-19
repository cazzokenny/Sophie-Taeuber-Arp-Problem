import Plus.Work69CutZ100
import Plus.Work69DropZ100s21123
import Plus.Work69DropZ100s21132
import Plus.Work69DropZ100s31122
import Plus.Work69DropZ100s31131
open Ring65
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem rejectZ100 {a b c d : Rat} {w : Five}
    (e0 : 3*(a^2+2*a*b+4*a+2*b+2)=2*w.center)
    (e1 : 3*(-2*a*b-2*a+2*b-c^2+2*c+1)=2*w.bottom)
    (e2 : 3*(2*b*c-2*b+c^2-2*c*d-2*c+2*d+1)=2*w.right)
    (e3 : 3*(2*c*d-2*c+d^2-4*d+2)=2*w.top)
    (m : w.legal 9) (u0 : cutZ100 w=true) : False := by
  have r : w∈(orders 9).filter cutZ100 := List.mem_filter.mpr ⟨(orderMem w).mpr m,u0⟩
  rw [show (orders 9).filter cutZ100=[⟨2,1,1,2,3⟩,⟨2,1,1,3,2⟩,⟨3,1,1,2,2⟩,⟨3,1,1,3,1⟩] by decide +kernel] at r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with rfl|rfl|rfl|rfl
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ100s21123 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ100s21132 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ100s31122 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ100s31131 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind

end Branch69
