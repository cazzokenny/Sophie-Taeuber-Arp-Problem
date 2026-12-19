import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP20101 (w : Five) : Bool :=
  Nat.blt (dot ⟨3,3,0,1,1⟩ w) (dot ⟨0,0,3,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,1⟩ w) (dot ⟨0,0,0,1,0⟩ w) &&
  Nat.blt (dot ⟨2,0,0,1,1⟩ w) (dot ⟨0,1,1,0,0⟩ w) &&
  Nat.blt (dot ⟨2,0,0,0,5⟩ w) (dot ⟨0,1,1,1,0⟩ w) &&
  Nat.blt (dot ⟨5,0,0,0,5⟩ w) (dot ⟨0,7,1,1,0⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,3⟩ w) (dot ⟨0,0,1,1,0⟩ w)

theorem wallsP20101 (h : gets k P2 ⟨false,true,false,true⟩ w) :
    gateP20101 w = true := by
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
  have h8 : 0≤(b) := by omega
  have h9 : 0<(-c) := by omega
  have h10 : 0≤(d) := by omega
  have h11 : 0<(-a-d) := by omega
  simp only [gateP20101,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨3,3,0,1,1⟩ ⟨0,0,3,0,0⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-c)) + 4*((-b+d)*(s+a)) + 6*((-b+d)*(-c)) + 6*((s+a)*(-c)) + 6*((s+b)*(-c)) + 4*((s-c-d)*(d)) + 2*((-c)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h9)) (Int.mul_pos (by decide) (Int.mul_pos h1 h2))) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_pos (by decide) (Int.mul_pos h2 h9))) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h9) h10)))
  · apply passLt paid ⟨0,0,0,0,1⟩ ⟨0,0,0,1,0⟩
    apply strictOf (g:=1) (y:=(-b+d)*(-a-d) + 2*((s+a)*(b)) + 2*((s+a)*(-a-d)) + (s+b)*(-a-d) + (s-d)*(s-d) + (s-d)*(-a-d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos h1 h11) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos h4 h11)) (Int.mul_pos h5 h5)) (Int.mul_pos h5 h11))
  · apply passLt paid ⟨2,0,0,1,1⟩ ⟨0,1,1,0,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(b)) + (-b+d)*(b) + 4*((-b+d)*(-c)) + (s+b)*(b) + 3*((s-d)*(b)) + 2*((s+a+b)*(d)) + 2*((s-c-d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_nonneg (Int.le_of_lt h1) h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_nonneg (Int.le_of_lt h4) h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))
  · apply passLt paid ⟨2,0,0,0,5⟩ ⟨0,1,1,1,0⟩
    apply strictOf (g:=2) (y:=3*((-a+c)*(-a-d)) + 6*((-b+d)*(b)) + 12*((-b+d)*(-c)) + 18*((s+a)*(b)) + 15*((s+a)*(-a-d)) + 3*((s-c)*(-a-d)) + 6*((s+b)*(b)) + 6*((s+b)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h11)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos (by decide) (Int.mul_pos h3 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11)))
  · apply passLt paid ⟨5,0,0,0,5⟩ ⟨0,7,1,1,0⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(s+a+b)) + 12*((-a+c)*(b)) + 12*((-a+c)*(-a-d)) + 6*((s+a)*(s+a+b)) + 18*((s+a)*(b)) + 12*((s+a)*(-a-d)) + 6*((-c)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8))) (Int.mul_pos (by decide) (Int.mul_pos h0 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos (by decide) (Int.mul_pos h9 h9)))
  · apply passLt paid ⟨1,1,0,0,3⟩ ⟨0,0,1,1,0⟩
    apply strictOf (g:=2) (y:=4*((-a+c)*(-c)) + 5*((-a+c)*(-a-d)) + 6*((-b+d)*(-c)) + 8*((s+a)*(b)) + 2*((s+a)*(-c)) + 13*((s+a)*(-a-d)) + 3*((s-c)*(-a-d)) + 6*((s+b)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h9)) (Int.mul_pos (by decide) (Int.mul_pos h0 h11))) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h9))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos (by decide) (Int.mul_pos h3 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h9)))

def passP20101 (k : Nat) := (orders k).filter gateP20101
theorem countP20101k10 : (passP20101 10).length=1 := by decide +kernel
theorem countP20101k11 : (passP20101 11).length=2 := by decide +kernel
theorem countP20101k13 : (passP20101 13).length=7 := by decide +kernel
theorem countP20101k17 : (passP20101 17).length=34 := by decide +kernel
#print axioms wallsP20101

end Gate66
