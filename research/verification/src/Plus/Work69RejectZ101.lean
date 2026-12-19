import Plus.Work69CutZ101
import Plus.Work69DropZ101s21114
import Plus.Work69DropZ101s31113
import Plus.Work69DropZ101s31212
import Plus.Work69DropZ101s32112
import Plus.Work69DropZ101s32121
open Ring65
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem rejectZ101 {a b c d : Rat} {w : Five}
    (e0 : 3*(a^2+2*a*b+4*a+2*b+2)=2*w.center)
    (e1 : 3*(-2*a*b-2*a+2*b-c^2+2*c+1)=2*w.bottom)
    (e2 : 3*(2*b*c-2*b+c^2-2*c*d-2*c-d^2+2*d+1)=2*w.right)
    (e3 : 3*(2*c*d-2*c+2*d^2-4*d+2)=2*w.top)
    (m : w.legal 9) (u0 : cutZ101 w=true) : False := by
  have r : w∈(orders 9).filter cutZ101 := List.mem_filter.mpr ⟨(orderMem w).mpr m,u0⟩
  rw [show (orders 9).filter cutZ101=[⟨2,1,1,1,4⟩,⟨3,1,1,1,3⟩,⟨3,1,2,1,2⟩,⟨3,2,1,1,2⟩,⟨3,2,1,2,1⟩] by decide +kernel] at r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with rfl|rfl|rfl|rfl|rfl
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ101s21114 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ101s31113 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ101s31212 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ101s32112 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ101s32121 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind

end Branch69
