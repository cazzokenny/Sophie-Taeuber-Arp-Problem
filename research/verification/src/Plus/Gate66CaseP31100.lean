import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP31100 (w : Five) : Bool :=
  Nat.blt (dot ⟨4,1,5,0,0⟩ w) (dot ⟨0,0,0,3,1⟩ w) &&
  Nat.blt (dot ⟨2,0,0,5,0⟩ w) (dot ⟨0,1,1,0,7⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨0,1,0,0,0⟩ w) &&
  Nat.blt (dot ⟨1,0,1,0,0⟩ w) (dot ⟨0,0,0,1,0⟩ w) &&
  Nat.blt (dot ⟨2,1,1,0,0⟩ w) (dot ⟨0,0,0,1,1⟩ w)

theorem wallsP31100 (h : gets k P3 ⟨true,true,false,false⟩ w) :
    gateP31100 w = true := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := h
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have h0 : 0<(-a+c) := by omega
  have h1 : 0<(-b+d) := by omega
  have h3 : 0<(s-c) := by omega
  have h4 : 0<(s+b) := by omega
  have h5 : 0<(s-d) := by omega
  have h6 : 0<(s+a+b) := by omega
  have h7 : 0<(s-c-d) := by omega
  have h8 : 0<(-b) := by omega
  have h9 : 0<(-d) := by omega
  have h10 : 0≤(a+d) := by omega
  have h11 : 0≤(b+c) := by omega
  simp only [gateP31100,Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨4,1,5,0,0⟩ ⟨0,0,0,3,1⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s-c-d)) + 4*((-a+c)*(-d)) + 4*((-a+c)*(b+c)) + 10*((-b+d)*(-d)) + 6*((-b+d)*(a+d)) + 10*((s-c)*(-d)) + 4*((s-c)*(b+c)) + 4*((s+b)*(-d)) + 6*((s-d)*(-d)) + 2*((-b)*(b+c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h7)) (Int.mul_pos (by decide) (Int.mul_pos h0 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h11))) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_pos (by decide) (Int.mul_pos h3 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11)))
  · apply passLt paid ⟨2,0,0,5,0⟩ ⟨0,1,1,0,7⟩
    apply strictOf (g:=1) (y:=6*((-b+d)*(s+a+b)) + 6*((-b+d)*(s-c-d)) + 12*((-b+d)*(a+d)) + 24*((s-d)*(a+d)) + 6*((-d)*(-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_pos (by decide) (Int.mul_pos h9 h9)))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨0,1,0,0,0⟩
    apply strictOf (g:=1) (y:=(-b+d)*(b+c) + 2*((s-c)*(-d)) + 2*((s-c)*(b+c)) + (s+b)*(s+b) + (s+b)*(b+c) + (s-d)*(b+c))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (Int.le_of_lt h1) h11) (Int.mul_pos (by decide) (Int.mul_pos h3 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos h4 h4)) (Int.mul_nonneg (Int.le_of_lt h4) h11)) (Int.mul_nonneg (Int.le_of_lt h5) h11))
  · apply passLt paid ⟨1,0,1,0,0⟩ ⟨0,0,0,1,0⟩
    apply strictOf (g:=3) (y:=6*((-a+c)*(s+b)) + 12*((-a+c)*(-d)) + 2*((-b+d)*(-d)) + 10*((s-c)*(-d)) + 4*((s-c)*(b+c)) + 2*((s+b)*(s-c-d)) + 4*((s-d)*(-d)) + (s-c-d)*(s-c-d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h4)) (Int.mul_pos (by decide) (Int.mul_pos h0 h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_pos (by decide) (Int.mul_pos h3 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h7))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_pos h7 h7))
  · apply passLt paid ⟨2,1,1,0,0⟩ ⟨0,0,0,1,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-d)) + 5*((-b+d)*(-d)) + 4*((-b+d)*(a+d)) + 3*((s+b)*(-d)) + (s-d)*(-d) + 2*((s+a+b)*(-b)) + 2*((s-c-d)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h9)) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos h5 h9)) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_pos (by decide) (Int.mul_pos h7 h8)))

def passP31100 (k : Nat) := (orders k).filter gateP31100
theorem countP31100k10 : (passP31100 10).length=1 := by decide +kernel
theorem countP31100k11 : (passP31100 11).length=2 := by decide +kernel
theorem countP31100k13 : (passP31100 13).length=6 := by decide +kernel
theorem countP31100k17 : (passP31100 17).length=33 := by decide +kernel
#print axioms wallsP31100

end Gate66
