import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT51110 (w : Five) : Bool :=
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨0,0,1,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,3⟩ w) (dot ⟨0,0,1,4,0⟩ w) &&
  Nat.blt (dot ⟨5,0,2,0,0⟩ w) (dot ⟨0,7,0,1,4⟩ w) &&
  Nat.blt (dot ⟨0,0,4,1,0⟩ w) (dot ⟨5,5,0,0,2⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,1⟩ w) (dot ⟨0,0,1,0,0⟩ w) &&
  Nat.blt (dot ⟨3,0,1,0,0⟩ w) (dot ⟨0,3,0,1,3⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨1,1,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,5,2⟩ w) (dot ⟨1,1,4,0,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,0,0⟩ w) (dot ⟨0,1,0,1,0⟩ w)

theorem wallsT51110 (h : gets k T5 ⟨true,true,true,false⟩ w) :
    gateT51110 w = true := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := h
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have h0 : 0<(-a+c) := by omega
  have h1 : 0<(-b+d) := by omega
  have h2 : 0<(s+a) := by omega
  have h3 : 0<(s+b-c-d) := by omega
  have h4 : 0<(s+b) := by omega
  have h5 : 0<(s-d) := by omega
  have h6 : 0<(s+a+b) := by omega
  have h7 : 0<(s-c-d) := by omega
  have h8 : 0<(-a) := by omega
  have h9 : 0<(-c) := by omega
  have h10 : 0<(-a-d) := by omega
  have h11 : 0≤(c+d) := by omega
  simp only [gateT51110,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨0,0,1,0,0⟩
    apply strictOf (g:=1) (y:=(-b+d)*(-c) + (s+a)*(s+a) + (s+b)*(-c) + 4*((s-d)*(-c)) + (s-c-d)*(-c))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos h1 h9) (Int.mul_pos h2 h2)) (Int.mul_pos h4 h9)) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_pos h7 h9))
  · apply passLt paid ⟨0,0,0,0,3⟩ ⟨0,0,1,4,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s-d)) + 2*((-a+c)*(s-c-d)) + 2*((-b+d)*(-a-d)) + 10*((s+a)*(-a-d)) + 2*((s+b)*(-a-d)) + 4*((s-d)*(-a-d)) + 3*((-c)*(-c)) + 2*((-a-d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_pos (by decide) (Int.mul_pos h0 h7))) (Int.mul_pos (by decide) (Int.mul_pos h1 h10))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10))) (Int.mul_pos (by decide) (Int.mul_pos h9 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h10) h11)))
  · apply passLt paid ⟨5,0,2,0,0⟩ ⟨0,7,0,1,4⟩
    apply strictOf (g:=2) (y:=6*((-a+c)*(-a+c)) + 24*((-a+c)*(s+a+b)) + 12*((-a+c)*(-a-d)) + 33*((-b+d)*(s+a+b)) + 6*((s+a)*(s+a+b)) + 24*((s+b-c-d)*(c+d)) + 6*((s+b)*(s+b)) + 3*((s+b)*(s+a+b)) + 9*((s-d)*(s+a+b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h0 h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6)))
  · apply passLt paid ⟨0,0,4,1,0⟩ ⟨5,5,0,0,2⟩
    apply strictOf (g:=1) (y:=3*((-a+c)*(-c)) + 6*((-a+c)*(c+d)) + 12*((-b+d)*(c+d)) + 12*((s+b)*(c+d)) + 12*((s-c-d)*(c+d)) + 3*((-a)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h11))) (Int.mul_pos (by decide) (Int.mul_pos h8 h9)))
  · apply passLt paid ⟨0,0,0,0,1⟩ ⟨0,0,1,0,0⟩
    apply strictOf (g:=1) (y:=(-b+d)*(-c) + (-b+d)*(-a-d) + 2*((s+a)*(-a-d)) + (s+b)*(-c) + (s+b)*(-a-d) + 2*((s-d)*(-c)) + (s-d)*(-a-d) + (s-c-d)*(-c))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos h1 h9) (Int.mul_pos h1 h10)) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos h4 h9)) (Int.mul_pos h4 h10)) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_pos h5 h10)) (Int.mul_pos h7 h9))
  · apply passLt paid ⟨3,0,1,0,0⟩ ⟨0,3,0,1,3⟩
    apply strictOf (g:=1) (y:=8*((-a+c)*(s+a+b)) + 6*((-a+c)*(-a-d)) + 9*((-b+d)*(s+a+b)) + 2*((s+a)*(s+a)) + 2*((s+a)*(s+a+b)) + 4*((s+b-c-d)*(c+d)) + 3*((s+b)*(s+a+b)) + (s-d)*(s+a+b) + 2*((-a-d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_pos (by decide) (Int.mul_pos h0 h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos h5 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h10) h11)))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨1,1,0,0,1⟩
    apply strictOf (g:=1) (y:=3*((-b+d)*(c+d)) + (s+a)*(s+a) + 3*((s+b)*(c+d)) + (s-d)*(c+d) + 2*((s-c-d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11)) (Int.mul_pos h2 h2)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_nonneg (Int.le_of_lt h5) h11)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h11)))
  · apply passLt paid ⟨0,0,0,5,2⟩ ⟨1,1,4,0,0⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-c)) + 3*((-b+d)*(-c)) + 3*((s+b)*(-c)) + 12*((s-d)*(-c)) + 9*((s-c-d)*(-c)) + 6*((-a)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h9)) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_pos (by decide) (Int.mul_pos h7 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11)))
  · apply passLt paid ⟨1,0,0,0,0⟩ ⟨0,1,0,1,0⟩
    apply strictOf (g:=5) (y:=14*((-a+c)*(s+a+b)) + 14*((-a+c)*(-a-d)) + 14*((-b+d)*(s+a+b)) + 6*((-b+d)*(-a-d)) + 10*((s+a)*(-a-d)) + 2*((s+b-c-d)*(s+b)) + 8*((s+b-c-d)*(c+d)) + 2*((s+b)*(s+a+b)) + 6*((s-d)*(s+a+b)) + 4*((s-d)*(-a-d)) + 3*((-c)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_pos (by decide) (Int.mul_pos h0 h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h10))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10))) (Int.mul_pos (by decide) (Int.mul_pos h9 h9)))

def passT51110 (k : Nat) := (orders k).filter gateT51110
theorem countT51110k10 : (passT51110 10).length=13 := by decide +kernel
theorem countT51110k11 : (passT51110 11).length=19 := by decide +kernel
theorem countT51110k13 : (passT51110 13).length=43 := by decide +kernel
theorem countT51110k17 : (passT51110 17).length=162 := by decide +kernel
#print axioms wallsT51110

end Gate66
