import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP31101 (w : Five) : Bool :=
  Nat.blt (dot ⟨5,2,5,0,0⟩ w) (dot ⟨0,0,0,4,1⟩ w) &&
  Nat.blt (dot ⟨1,0,1,4,0⟩ w) (dot ⟨0,2,0,0,5⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,0⟩ w) (dot ⟨0,0,0,1,0⟩ w) &&
  Nat.blt (dot ⟨1,0,1,0,0⟩ w) (dot ⟨0,0,0,1,0⟩ w) &&
  Nat.blt (dot ⟨1,3,0,0,0⟩ w) (dot ⟨0,0,4,1,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨0,1,0,0,1⟩ w)

theorem wallsP31101 (h : gets k P3 ⟨true,true,false,true⟩ w) :
    gateP31101 w = true := by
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
  have h9 : 0<(-d) := by omega
  have h10 : 0≤(a+d) := by omega
  have h11 : 0<(-b-c) := by omega
  simp only [gateP31101,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨5,2,5,0,0⟩ ⟨0,0,0,4,1⟩
    apply strictOf (g:=2) (y:=12*((-a+c)*(s+a+b)) + 21*((-a+c)*(-d)) + 12*((-b+d)*(-d)) + 9*((s+a)*(-d)) + 33*((s-c)*(-d)) + 6*((s-d)*(-d)) + 12*((a+d)*(a+d)) + 12*((a+d)*(-b-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_pos (by decide) (Int.mul_pos h0 h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_pos (by decide) (Int.mul_pos h2 h9))) (Int.mul_pos (by decide) (Int.mul_pos h3 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 (Int.le_of_lt h11))))
  · apply passLt paid ⟨1,0,1,4,0⟩ ⟨0,2,0,0,5⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+b)) + 4*((-a+c)*(s+a+b)) + 6*((-b+d)*(a+d)) + 4*((s+a)*(a+d)) + 4*((s-c)*(a+d)) + 16*((s-d)*(a+d)) + 2*((-b)*(-d)) + (-d)*(-d) + 4*((-d)*(-b-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h4)) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_pos (by decide) (Int.mul_pos h8 h9))) (Int.mul_pos h9 h9)) (Int.mul_pos (by decide) (Int.mul_pos h9 h11)))
  · apply passLt paid ⟨1,1,0,0,0⟩ ⟨0,0,0,1,0⟩
    apply strictOf (g:=2) (y:=4*((-a+c)*(s-c-d)) + 4*((-a+c)*(-d)) + (-b+d)*(-d) + 5*((s+b)*(-d)) + 3*((s-d)*(-d)) + 4*((s+a+b)*(-b-c)) + 4*((s-c-d)*(-b-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h7)) (Int.mul_pos (by decide) (Int.mul_pos h0 h9))) (Int.mul_pos h1 h9)) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_pos (by decide) (Int.mul_pos h6 h11))) (Int.mul_pos (by decide) (Int.mul_pos h7 h11)))
  · apply passLt paid ⟨1,0,1,0,0⟩ ⟨0,0,0,1,0⟩
    apply strictOf (g:=2) (y:=4*((-a+c)*(s+b)) + 9*((-a+c)*(-d)) + (s+a)*(-d) + 9*((s-c)*(-d)) + 2*((s+b)*(s+b)) + 2*((s-d)*(-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h4)) (Int.mul_pos (by decide) (Int.mul_pos h0 h9))) (Int.mul_pos h2 h9)) (Int.mul_pos (by decide) (Int.mul_pos h3 h9))) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9)))
  · apply passLt paid ⟨1,3,0,0,0⟩ ⟨0,0,4,1,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s-c-d)) + 2*((-a+c)*(-d)) + 2*((-b+d)*(s-c)) + 2*((-b+d)*(s-c-d)) + 2*((-b+d)*(-b-c)) + 2*((s+a)*(-b-c)) + 2*((s-c)*(-b-c)) + 12*((s+b)*(-b-c)) + 3*((-d)*(-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h7)) (Int.mul_pos (by decide) (Int.mul_pos h0 h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos (by decide) (Int.mul_pos h3 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h9 h9)))
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨0,1,0,0,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+b)) + 2*((-b+d)*(a+d)) + (s+b)*(s+b) + 2*((s+b)*(a+d)) + 4*((s-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h4)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_pos h4 h4)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10)))

def passP31101 (k : Nat) := (orders k).filter gateP31101
theorem countP31101k10 : (passP31101 10).length=1 := by decide +kernel
theorem countP31101k11 : (passP31101 11).length=3 := by decide +kernel
theorem countP31101k13 : (passP31101 13).length=8 := by decide +kernel
theorem countP31101k17 : (passP31101 17).length=35 := by decide +kernel
#print axioms wallsP31101

end Gate66
