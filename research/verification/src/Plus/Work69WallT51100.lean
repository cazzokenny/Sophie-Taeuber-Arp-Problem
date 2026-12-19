import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT51100 (w : Five) : Bool :=
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨0,0,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨0,0,1,0,0⟩ w)

theorem wallsT51100 (h : gets k T5 ⟨true,true,false,false⟩ w) :
    gateT51100 w = true := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := h
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have h1 : 0<(-b+d) := by omega
  have h2 : 0<(s+a) := by omega
  have h4 : 0<(s+b) := by omega
  have h5 : 0<(s-d) := by omega
  have h7 : 0<(s-c-d) := by omega
  have h9 : 0<(-c) := by omega
  have h10 : 0≤(a+d) := by omega
  simp only [gateT51100,Bool.and_eq_true]
  refine ⟨?_,?_⟩
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩
    apply strictOf (g:=1) (y:=(-b+d)*(a+d) + (s+a)*(s+a) + (s+b)*(a+d) + 2*((s-d)*(-c)) + 3*((s-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (Int.le_of_lt h1) h10) (Int.mul_pos h2 h2)) (Int.mul_nonneg (Int.le_of_lt h4) h10)) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10)))
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨0,0,1,0,0⟩
    apply strictOf (g:=1) (y:=(-b+d)*(-c) + (s+b)*(-c) + 3*((s-d)*(-c)) + 2*((s-d)*(a+d)) + (s-c-d)*(s-c-d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos h1 h9) (Int.mul_pos h4 h9)) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_pos h7 h7))

end Gate66
