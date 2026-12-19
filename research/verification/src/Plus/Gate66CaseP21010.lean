import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP21010 (w : Five) : Bool :=
  Nat.blt (dot ⟨2,1,1,0,0⟩ w) (dot ⟨0,0,0,1,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨0,1,0,0,1⟩ w) &&
  Nat.blt (dot ⟨1,0,1,0,0⟩ w) (dot ⟨0,0,0,1,0⟩ w) &&
  Nat.blt (dot ⟨2,0,0,5,0⟩ w) (dot ⟨0,1,1,0,7⟩ w)

theorem wallsP21010 (h : gets k P2 ⟨true,false,true,false⟩ w) :
    gateP21010 w = true := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := h
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have h0 : 0<(-a+c) := by omega
  have h1 : 0<(-b+d) := by omega
  have h2 : 0<(s+a) := by omega
  have h3 : 0<(s-c) := by omega
  have h4 : 0<(s+b) := by omega
  have h5 : 0<(s-d) := by omega
  have h6 : 0<(s+a+b) := by omega
  have h7 : 0<(s-c-d) := by omega
  have h8 : 0<(-b) := by omega
  have h10 : 0<(-d) := by omega
  have h11 : 0≤(a+d) := by omega
  simp only [gateP21010,Bool.and_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨2,1,1,0,0⟩ ⟨0,0,0,1,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-d)) + 5*((-b+d)*(-d)) + 4*((-b+d)*(a+d)) + 3*((s+b)*(-d)) + (s-d)*(-d) + 2*((s+a+b)*(-b)) + 2*((s-c-d)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h10)) (Int.mul_pos (by decide) (Int.mul_pos h1 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_pos h5 h10)) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_pos (by decide) (Int.mul_pos h7 h8)))
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨0,1,0,0,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+b)) + 2*((-a+c)*(a+d)) + 2*((s+a)*(a+d)) + 2*((s-c)*(a+d)) + 2*((s-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h4)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11)))
  · apply passLt paid ⟨1,0,1,0,0⟩ ⟨0,0,0,1,0⟩
    apply strictOf (g:=2) (y:=4*((-a+c)*(s+b)) + 9*((-a+c)*(-d)) + (s+a)*(-d) + 9*((s-c)*(-d)) + 2*((s-d)*(-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h4)) (Int.mul_pos (by decide) (Int.mul_pos h0 h10))) (Int.mul_pos h2 h10)) (Int.mul_pos (by decide) (Int.mul_pos h3 h10))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10)))
  · apply passLt paid ⟨2,0,0,5,0⟩ ⟨0,1,1,0,7⟩
    apply strictOf (g:=1) (y:=6*((-b+d)*(s+a+b)) + 6*((-b+d)*(s-c-d)) + 12*((-b+d)*(a+d)) + 24*((s-d)*(a+d)) + 6*((-d)*(-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11))) (Int.mul_pos (by decide) (Int.mul_pos h10 h10)))

def passP21010 (k : Nat) := (orders k).filter gateP21010
theorem countP21010k10 : (passP21010 10).length=2 := by decide +kernel
theorem countP21010k11 : (passP21010 11).length=4 := by decide +kernel
theorem countP21010k13 : (passP21010 13).length=12 := by decide +kernel
theorem countP21010k17 : (passP21010 17).length=61 := by decide +kernel
#print axioms wallsP21010

end Gate66
