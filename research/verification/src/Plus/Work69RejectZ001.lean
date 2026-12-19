import Plus.Work69CutZ001
import Plus.Work69DropZ001s11115
import Plus.Work69DropZ001s12114
import Plus.Work69DropZ001s12123
import Plus.Work69DropZ001s12213
import Plus.Work69DropZ001s13113
import Plus.Work69DropZ001s13122
import Plus.Work69DropZ001s13212
import Plus.Work69DropZ001s13221
import Plus.Work69DropZ001s13311
import Plus.Work69DropZ001s14112
import Plus.Work69DropZ001s14121
import Plus.Work69DropZ001s14211
import Plus.Work69DropZ001s15111
import Plus.Work69DropZ001s22113
import Plus.Work69DropZ001s22122
import Plus.Work69DropZ001s22212
import Plus.Work69DropZ001s22221
import Plus.Work69DropZ001s23112
import Plus.Work69DropZ001s23121
import Plus.Work69DropZ001s23211
import Plus.Work69DropZ001s24111
open Ring65
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem rejectZ001 {a b c d : Rat} {w : Five}
    (hc : -1<c)
    (e0 : 3*(2*a^2+2*a*b+4*a+2*b+2)=2*w.center)
    (e1 : 3*(-a^2-2*a*b-2*a+2*b-c^2+2*c+1)=2*w.bottom)
    (e2 : 3*(2*b*c-2*b+c^2-2*c*d-2*c-d^2+2*d+1)=2*w.right)
    (e3 : 3*(2*c*d-2*c+2*d^2-4*d+2)=2*w.top)
    (m : w.legal 9) (u0 : cutZ001 w=true) : False := by
  have r : w∈(orders 9).filter cutZ001 := List.mem_filter.mpr ⟨(orderMem w).mpr m,u0⟩
  rw [show (orders 9).filter cutZ001=[⟨1,1,1,1,5⟩,⟨1,2,1,1,4⟩,⟨1,2,1,2,3⟩,⟨1,2,2,1,3⟩,⟨1,3,1,1,3⟩,⟨2,2,1,1,3⟩,⟨1,3,1,2,2⟩,⟨2,2,1,2,2⟩,⟨1,3,2,1,2⟩,⟨2,2,2,1,2⟩,⟨1,4,1,1,2⟩,⟨2,3,1,1,2⟩,⟨1,3,2,2,1⟩,⟨2,2,2,2,1⟩,⟨1,4,1,2,1⟩,⟨2,3,1,2,1⟩,⟨1,3,3,1,1⟩,⟨1,4,2,1,1⟩,⟨2,3,2,1,1⟩,⟨1,5,1,1,1⟩,⟨2,4,1,1,1⟩] by decide +kernel] at r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s11115 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s12114 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s12123 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s12213 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s13113 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s22113 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s13122 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s22122 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s13212 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s22212 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s14112 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s23112 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s13221 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s22221 (a:=a) (b:=b) (c:=c) (d:=d) hc <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s14121 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s23121 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s13311 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s14211 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s23211 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s15111 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind
  · simp only [Rat.natCast_ofNat] at e0 e1 e2 e3
    apply dropZ001s24111 (a:=a) (b:=b) (c:=c) (d:=d) <;> grind

end Branch69
