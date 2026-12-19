import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP31110 (w : Five) : Bool :=
  Nat.blt (dot ⟨1,0,2,0,0⟩ w) (dot ⟨0,0,0,1,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨0,1,0,0,0⟩ w) &&
  Nat.blt (dot ⟨8,5,5,0,0⟩ w) (dot ⟨0,0,0,7,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,1⟩ w) (dot ⟨0,0,0,1,0⟩ w) &&
  Nat.blt (dot ⟨1,1,1,0,0⟩ w) (dot ⟨0,0,0,1,1⟩ w) &&
  Nat.blt (dot ⟨1,0,1,0,0⟩ w) (dot ⟨0,2,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,4,0,0⟩ w) (dot ⟨2,2,0,0,1⟩ w)

theorem wallsP31110 (h : gets k P3 ⟨true,true,true,false⟩ w) :
    gateP31110 w = true := by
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
  have h10 : 0<(-a-d) := by omega
  have h11 : 0≤(b+c) := by omega
  simp only [gateP31110,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨1,0,2,0,0⟩ ⟨0,0,0,1,0⟩
    apply strictOf (g:=6) (y:=13*((-a+c)*(-d)) + 5*((-a+c)*(b+c)) + 14*((-b+d)*(-d)) + 27*((s-c)*(-d)) + 17*((s-c)*(b+c)) + (s+b)*(-a-d) + 9*((s-d)*(-d)) + 7*((s-d)*(b+c)) + 6*((s+a+b)*(-a-d)) + 5*((s-c-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h11))) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_pos (by decide) (Int.mul_pos h3 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos h4 h10)) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11))) (Int.mul_pos (by decide) (Int.mul_pos h6 h10))) (Int.mul_pos (by decide) (Int.mul_pos h7 h10)))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨0,1,0,0,0⟩
    apply strictOf (g:=1) (y:=(-b+d)*(b+c) + 2*((s-c)*(-d)) + 2*((s-c)*(b+c)) + (s+b)*(s+b) + (s+b)*(b+c) + (s-d)*(b+c))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (Int.le_of_lt h1) h11) (Int.mul_pos (by decide) (Int.mul_pos h3 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos h4 h4)) (Int.mul_nonneg (Int.le_of_lt h4) h11)) (Int.mul_nonneg (Int.le_of_lt h5) h11))
  · apply passLt paid ⟨8,5,5,0,0⟩ ⟨0,0,0,7,1⟩
    apply strictOf (g:=1) (y:=24*((-a+c)*(-d)) + 6*((-b+d)*(-d)) + 18*((s-c)*(-d)) + 6*((s+b)*(-a-d)) + 6*((s-d)*(-d)) + 6*((s+a+b)*(-b)) + 6*((s+a+b)*(-a-d)) + 6*((s-c-d)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h9)) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_pos (by decide) (Int.mul_pos h3 h9))) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_pos (by decide) (Int.mul_pos h6 h10))) (Int.mul_pos (by decide) (Int.mul_pos h7 h8)))
  · apply passLt paid ⟨0,0,0,0,1⟩ ⟨0,0,0,1,0⟩
    apply strictOf (g:=1) (y:=(-a+c)*(-a-d) + (-b+d)*(-a-d) + 3*((s+a)*(-a-d)) + (s-c)*(-d) + (s+b)*(s-c-d) + (s-d)*(-a-d) + (s+a+b)*(b+c))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos h0 h10) (Int.mul_pos h1 h10)) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos h3 h9)) (Int.mul_pos h4 h7)) (Int.mul_pos h5 h10)) (Int.mul_nonneg (Int.le_of_lt h6) h11))
  · apply passLt paid ⟨1,1,1,0,0⟩ ⟨0,0,0,1,1⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(-d)) + 2*((s+a)*(-b)) + 4*((s-c)*(-d)) + 2*((s+a+b)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h9)) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h3 h9))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8)))
  · apply passLt paid ⟨1,0,1,0,0⟩ ⟨0,2,0,0,1⟩
    apply strictOf (g:=2) (y:=9*((-b+d)*(s+a+b)) + 2*((s+a)*(s+a+b)) + 2*((s-c)*(-d)) + 4*((s-c)*(b+c)) + 5*((s+b)*(s-c-d)) + (s+b)*(-a-d) + 11*((s+b)*(b+c)) + (s-d)*(s+a+b) + 2*((s-c-d)*(b+c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_pos (by decide) (Int.mul_pos h3 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h7))) (Int.mul_pos h4 h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos h5 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h11)))
  · apply passLt paid ⟨0,0,4,0,0⟩ ⟨2,2,0,0,1⟩
    apply strictOf (g:=1) (y:=6*((-b+d)*(-b)) + 10*((-b+d)*(b+c)) + 4*((s-c)*(-d)) + 6*((s-c)*(b+c)) + 4*((s+b)*(b+c)) + 2*((s-d)*(b+c)) + (s+a+b)*(s+a+b) + 2*((s+a+b)*(-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_pos (by decide) (Int.mul_pos h3 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11))) (Int.mul_pos h6 h6)) (Int.mul_pos (by decide) (Int.mul_pos h6 h9)))

def passP31110 (k : Nat) := (orders k).filter gateP31110
theorem countP31110k10 : (passP31110 10).length=2 := by decide +kernel
theorem countP31110k11 : (passP31110 11).length=6 := by decide +kernel
theorem countP31110k13 : (passP31110 13).length=16 := by decide +kernel
theorem countP31110k17 : (passP31110 17).length=71 := by decide +kernel
#print axioms wallsP31110

end Gate66
