import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT50011 (w : Five) : Bool :=
  Nat.blt (dot ⟨1,1,0,0,0⟩ w) (dot ⟨0,0,1,0,0⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,0⟩ w) (dot ⟨0,0,0,0,1⟩ w)

theorem wallsT50011 (h : gets k T5 ⟨false,false,true,true⟩ w) :
    gateT50011 w = true := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := h
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have h1 : 0<(-b+d) := by omega
  have h3 : 0<(s+b-c-d) := by omega
  have h4 : 0<(s+b) := by omega
  have h5 : 0<(s-d) := by omega
  have h6 : 0<(s+a+b) := by omega
  have h8 : 0≤(a) := by omega
  have h11 : 0<(-c-d) := by omega
  simp only [gateT50011,Bool.and_eq_true]
  refine ⟨?_,?_⟩
  · apply passLt paid ⟨1,1,0,0,0⟩ ⟨0,0,1,0,0⟩
    apply strictOf (g:=1) (y:=(-b+d)*(-b+d) + 2*((-b+d)*(s+a+b)) + 5*((-b+d)*(-c-d)) + (s+b-c-d)*(s+b-c-d) + 2*((s+b)*(a)) + 3*((s+b)*(-c-d)) + (s-d)*(-c-d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos h1 h1) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos h3 h3)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos h5 h11))
  · apply passLt paid ⟨1,1,0,0,0⟩ ⟨0,0,0,0,1⟩
    apply strictOf (g:=1) (y:=(-b+d)*(-b+d) + 2*((-b+d)*(s+a+b)) + 3*((-b+d)*(a)) + 2*((-b+d)*(-c-d)) + 3*((s+b)*(a)) + 2*((s+b)*(-c-d)) + (s-d)*(a) + (s+a+b)*(s+a+b))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos h1 h1) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_nonneg (Int.le_of_lt h5) h8)) (Int.mul_pos h6 h6))

end Gate66
