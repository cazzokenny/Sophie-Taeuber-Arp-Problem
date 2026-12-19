import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP10101 (w : Five) : Bool :=
  Nat.blt (dot ⟨3,1,1,3,0⟩ w) (dot ⟨0,0,0,0,3⟩ w) &&
  Nat.blt (dot ⟨2,1,1,0,0⟩ w) (dot ⟨0,0,0,1,1⟩ w) &&
  Nat.blt (dot ⟨5,0,5,0,0⟩ w) (dot ⟨0,1,0,7,1⟩ w) &&
  Nat.blt (dot ⟨1,0,1,1,0⟩ w) (dot ⟨0,1,0,0,1⟩ w)

theorem wallsP10101 (h : gets k P1 ⟨false,true,false,true⟩ w) :
    gateP10101 w = true := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := h
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have h0 : 0<(-a+c) := by omega
  have h1 : 0<(-b+d) := by omega
  have h3 : 0<(s-c) := by omega
  have h4 : 0<(s+b) := by omega
  have h5 : 0<(s-d) := by omega
  have h6 : 0<(s+a+b) := by omega
  have h7 : 0<(s-c-d) := by omega
  have h8 : 0≤(a) := by omega
  have h9 : 0<(-b) := by omega
  have h10 : 0≤(c) := by omega
  have h11 : 0<(-d) := by omega
  simp only [gateP10101,Bool.and_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨3,1,1,3,0⟩ ⟨0,0,0,0,3⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(a)) + 4*((-b+d)*(s-c)) + 8*((-b+d)*(a)) + 4*((s-c)*(a)) + 6*((s-d)*(a)) + 4*((s+a+b)*(-b)) + 2*((s-c-d)*(a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8))) (Int.mul_pos (by decide) (Int.mul_pos h6 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h8)))
  · apply passLt paid ⟨2,1,1,0,0⟩ ⟨0,0,0,1,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-d)) + 4*((-b+d)*(a)) + (-b+d)*(-d) + 3*((s+b)*(-d)) + (s-d)*(-d) + 2*((s+a+b)*(-b)) + 2*((s-c-d)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h11)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_pos h1 h11)) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos h5 h11)) (Int.mul_pos (by decide) (Int.mul_pos h6 h9))) (Int.mul_pos (by decide) (Int.mul_pos h7 h9)))
  · apply passLt paid ⟨5,0,5,0,0⟩ ⟨0,1,0,7,1⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(s+b)) + 24*((-a+c)*(-d)) + 24*((s-c)*(-d)) + 6*((a)*(a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h4)) (Int.mul_pos (by decide) (Int.mul_pos h0 h11))) (Int.mul_pos (by decide) (Int.mul_pos h3 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h8 h8)))
  · apply passLt paid ⟨1,0,1,1,0⟩ ⟨0,1,0,0,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+a+b)) + 2*((-b+d)*(a)) + 4*((s-c)*(a)) + 2*((s-d)*(a)) + 2*((s+a+b)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h10)))

def passP10101 (k : Nat) := (orders k).filter gateP10101
theorem countP10101k10 : (passP10101 10).length=3 := by decide +kernel
theorem countP10101k11 : (passP10101 11).length=7 := by decide +kernel
theorem countP10101k13 : (passP10101 13).length=21 := by decide +kernel
theorem countP10101k17 : (passP10101 17).length=79 := by decide +kernel
#print axioms wallsP10101

end Gate66
