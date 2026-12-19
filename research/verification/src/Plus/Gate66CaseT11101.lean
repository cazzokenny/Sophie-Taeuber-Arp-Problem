import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT11101 (w : Five) : Bool :=
  Nat.blt (dot ⟨13,7,0,0,1⟩ w) (dot ⟨0,0,11,5,0⟩ w) &&
  Nat.blt (dot ⟨3,0,0,0,0⟩ w) (dot ⟨0,2,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨0,1,1,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,1⟩ w) (dot ⟨1,1,0,3,0⟩ w) &&
  Nat.blt (dot ⟨0,2,0,0,0⟩ w) (dot ⟨1,0,1,1,1⟩ w) &&
  Nat.blt (dot ⟨3,0,1,0,0⟩ w) (dot ⟨0,3,0,1,1⟩ w) &&
  Nat.blt (dot ⟨5,5,0,0,0⟩ w) (dot ⟨0,0,7,1,1⟩ w) &&
  Nat.blt (dot ⟨7,4,0,0,1⟩ w) (dot ⟨0,0,5,5,0⟩ w) &&
  Nat.blt (dot ⟨2,0,0,0,0⟩ w) (dot ⟨0,1,0,0,1⟩ w) &&
  Nat.blt (dot ⟨1,1,0,1,1⟩ w) (dot ⟨0,0,5,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,1⟩ w) (dot ⟨3,3,0,1,0⟩ w) &&
  Nat.blt (dot ⟨0,1,1,0,1⟩ w) (dot ⟨5,0,0,5,0⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,1⟩ w) (dot ⟨0,0,1,3,0⟩ w) &&
  Nat.blt (dot ⟨3,0,0,1,0⟩ w) (dot ⟨0,1,1,0,3⟩ w) &&
  Nat.blt (dot ⟨0,0,0,3,1⟩ w) (dot ⟨3,3,3,0,0⟩ w) &&
  Nat.blt (dot ⟨0,11,0,0,0⟩ w) (dot ⟨19,0,1,7,13⟩ w)

theorem wallsT11101 (h : gets k T1 ⟨true,true,false,true⟩ w) :
    gateT11101 w = true := by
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
  have h9 : 0<(-b) := by omega
  have h10 : 0≤(d) := by omega
  have h11 : 0<(-c-d) := by omega
  simp only [gateT11101,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨13,7,0,0,1⟩ ⟨0,0,11,5,0⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(-a+c)) + 18*((-a+c)*(-c-d)) + 6*((-b+d)*(s+a+b)) + 6*((-b+d)*(d)) + 42*((-b+d)*(-c-d)) + 6*((s+a)*(d)) + 30*((s+b)*(-c-d)) + 12*((s+a+b)*(-a)) + 6*((s+a+b)*(-b)) + 6*((s-c-d)*(-c-d)) + 6*((-a)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h11))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_pos (by decide) (Int.mul_pos h6 h9))) (Int.mul_pos (by decide) (Int.mul_pos h7 h11))) (Int.mul_pos (by decide) (Int.mul_pos h8 h11)))
  · apply passLt paid ⟨3,0,0,0,0⟩ ⟨0,2,0,0,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-a+c)) + 2*((-a+c)*(s+b-c-d)) + 2*((-a+c)*(s+a+b)) + 7*((-b+d)*(s+a+b)) + 4*((-b+d)*(-c-d)) + 3*((s+b)*(s+a+b)) + 3*((s-d)*(s+a+b)) + 2*((-b)*(-c-d)) + (d)*(d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h9 h11))) (Int.mul_nonneg h10 h10))
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨0,1,1,0,0⟩
    apply strictOf (g:=2) (y:=(-b+d)*(d) + 5*((s+b)*(d)) + 4*((s-d)*(s+a+b)) + 3*((s-d)*(d)) + 4*((s-c-d)*(d)) + 4*((-b)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt h1) h10) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10))) (Int.mul_pos (by decide) (Int.mul_pos h9 h11)))
  · apply passLt paid ⟨0,0,1,0,1⟩ ⟨1,1,0,3,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-a+c)) + 2*((-a+c)*(-b+d)) + 2*((-a+c)*(s+b)) + 2*((-a+c)*(s-d)) + 4*((-a+c)*(s-c-d)) + 4*((s+a)*(-a)) + 4*((s-d)*(-c-d)) + 2*((s+a+b)*(s+a+b)) + 2*((-c-d)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h1))) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_pos (by decide) (Int.mul_pos h0 h5))) (Int.mul_pos (by decide) (Int.mul_pos h0 h7))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h5 h11))) (Int.mul_pos (by decide) (Int.mul_pos h6 h6))) (Int.mul_pos (by decide) (Int.mul_pos h11 h11)))
  · apply passLt paid ⟨0,2,0,0,0⟩ ⟨1,0,1,1,1⟩
    apply strictOf (g:=1) (y:=3*((-b+d)*(-b)) + 3*((s+b)*(-b)) + 6*((s+b)*(-c-d)) + 3*((s-d)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h9)) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9)))
  · apply passLt paid ⟨3,0,1,0,0⟩ ⟨0,3,0,1,1⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s+b)) + 4*((-a+c)*(s-d)) + 8*((-b+d)*(s+a+b)) + 4*((s+b)*(s+a+b)) + 4*((s-d)*(s+a+b)) + 8*((-b)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h4)) (Int.mul_pos (by decide) (Int.mul_pos h0 h5))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h9 h11)))
  · apply passLt paid ⟨5,5,0,0,0⟩ ⟨0,0,7,1,1⟩
    apply strictOf (g:=1) (y:=6*((-b+d)*(s+a)) + 6*((-b+d)*(s+a+b)) + 6*((-b+d)*(d)) + 24*((-b+d)*(-c-d)) + 24*((s+b)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h2)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11)))
  · apply passLt paid ⟨7,4,0,0,1⟩ ⟨0,0,5,5,0⟩
    apply strictOf (g:=2) (y:=15*((-a+c)*(-a+c)) + 9*((-a+c)*(s-d)) + 30*((-a+c)*(-c-d)) + 39*((-b+d)*(-c-d)) + 9*((s+a)*(d)) + 3*((s+b-c-d)*(-b)) + 30*((s+b)*(-c-d)) + 15*((s+a+b)*(-a)) + 9*((s+a+b)*(-b)) + 15*((s-c-d)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h5))) (Int.mul_pos (by decide) (Int.mul_pos h0 h11))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h10))) (Int.mul_pos (by decide) (Int.mul_pos h3 h9))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_pos (by decide) (Int.mul_pos h6 h9))) (Int.mul_pos (by decide) (Int.mul_pos h7 h11)))
  · apply passLt paid ⟨2,0,0,0,0⟩ ⟨0,1,0,0,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-a+c)) + 2*((-a+c)*(s+a+b)) + 2*((-a+c)*(-c-d)) + 4*((-b+d)*(s+a+b)) + 2*((-b+d)*(-c-d)) + (s+a)*(s+a) + (s+b)*(s+a+b) + 2*((s-d)*(s+a+b)) + (s+a+b)*(-a) + 2*((-b)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h0 h11))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos h2 h2)) (Int.mul_pos h4 h6)) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos h6 h8)) (Int.mul_pos (by decide) (Int.mul_pos h9 h11)))
  · apply passLt paid ⟨1,1,0,1,1⟩ ⟨0,0,5,0,0⟩
    apply strictOf (g:=1) (y:=6*((-b+d)*(-c-d)) + 6*((s+b)*(-c-d)) + 6*((s-d)*(-c-d)) + 12*((s-c-d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h11)) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))
  · apply passLt paid ⟨0,0,1,0,1⟩ ⟨3,3,0,1,0⟩
    apply strictOf (g:=1) (y:=8*((-a+c)*(-b+d)) + 8*((-a+c)*(s+b)) + 4*((s+a)*(-a)) + 4*((s+a)*(d)) + 4*((s+a+b)*(s+a+b)) + 6*((d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h10))) (Int.mul_pos (by decide) (Int.mul_pos h6 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h10)))
  · apply passLt paid ⟨0,1,1,0,1⟩ ⟨5,0,0,5,0⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(-b+d)) + 12*((-a+c)*(s-d)) + 6*((-b+d)*(-b)) + 12*((s-d)*(-c-d)) + 6*((-b)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h5))) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h9) h10)))
  · apply passLt paid ⟨1,1,0,0,1⟩ ⟨0,0,1,3,0⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s-d)) + 4*((-b+d)*(-c-d)) + 4*((s+b)*(-c-d)) + 4*((s-d)*(-a)) + 4*((s-d)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8))) (Int.mul_pos (by decide) (Int.mul_pos h5 h11)))
  · apply passLt paid ⟨3,0,0,1,0⟩ ⟨0,1,1,0,3⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(-b+d)) + 8*((-b+d)*(s+a+b)) + 8*((-b+d)*(-c-d)) + 4*((s+a)*(s+a)) + 4*((s-d)*(s+a+b)) + 4*((s+a+b)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h1)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8)))
  · apply passLt paid ⟨0,0,0,3,1⟩ ⟨3,3,3,0,0⟩
    apply strictOf (g:=1) (y:=8*((-a+c)*(d)) + 4*((-b+d)*(-a)) + 3*((-b+d)*(d)) + 4*((s+b)*(s+a+b)) + 3*((s+b)*(d)) + (s-d)*(d) + 8*((s-c-d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10)) (Int.mul_pos (by decide) (Int.mul_pos h1 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (Int.le_of_lt h5) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))
  · apply passLt paid ⟨0,11,0,0,0⟩ ⟨19,0,1,7,13⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(-b+d)) + 48*((-a+c)*(-b)) + 54*((-b+d)*(-b)) + 12*((s+a)*(s-d)) + 24*((s-d)*(-c-d)) + 48*((s+a+b)*(-b)) + 6*((-b)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_pos (by decide) (Int.mul_pos h2 h5))) (Int.mul_pos (by decide) (Int.mul_pos h5 h11))) (Int.mul_pos (by decide) (Int.mul_pos h6 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h9) h10)))

def passT11101 (k : Nat) := (orders k).filter gateT11101
theorem countT11101k10 : (passT11101 10).length=10 := by decide +kernel
theorem countT11101k11 : (passT11101 11).length=18 := by decide +kernel
theorem countT11101k13 : (passT11101 13).length=37 := by decide +kernel
theorem countT11101k17 : (passT11101 17).length=134 := by decide +kernel
#print axioms wallsT11101

end Gate66
