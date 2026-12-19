import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT51010 (w : Five) : Bool :=
  Nat.blt (dot ⟨0,0,0,0,2⟩ w) (dot ⟨0,0,1,2,0⟩ w) &&
  Nat.ble (dot ⟨0,0,2,0,0⟩ w) (dot ⟨0,0,0,2,1⟩ w) &&
  Nat.blt (dot ⟨5,0,2,0,0⟩ w) (dot ⟨0,7,0,1,4⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,2⟩ w) (dot ⟨2,2,1,0,0⟩ w) &&
  Nat.blt (dot ⟨5,0,0,0,2⟩ w) (dot ⟨0,7,4,1,0⟩ w) &&
  Nat.ble (dot ⟨0,0,2,0,0⟩ w) (dot ⟨2,2,0,0,1⟩ w) &&
  Nat.blt (dot ⟨3,0,1,0,0⟩ w) (dot ⟨0,3,0,1,3⟩ w) &&
  Nat.blt (dot ⟨2,0,1,0,0⟩ w) (dot ⟨0,4,0,0,3⟩ w) &&
  Nat.blt (dot ⟨2,0,0,0,1⟩ w) (dot ⟨0,4,3,0,0⟩ w) &&
  Nat.blt (dot ⟨3,0,0,0,1⟩ w) (dot ⟨0,3,3,1,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨0,2,0,0,1⟩ w) &&
  Nat.blt (dot ⟨1,0,1,0,0⟩ w) (dot ⟨0,1,0,1,1⟩ w)

theorem wallsT51010 (h : gets k T5 ⟨true,false,true,false⟩ w) :
    gateT51010 w = true := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := h
  have hs := (heightBounds cell).1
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
  have h9 : 0≤(c) := by omega
  have h10 : 0<(-a-d) := by omega
  have h11 : 0≤(c+d) := by omega
  simp only [gateT51010,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨0,0,0,0,2⟩ ⟨0,0,1,2,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-a-d)) + (-b+d)*(-a-d) + 8*((s+a)*(-a-d)) + (s+b)*(-a-d) + (s-d)*(-a-d) + 2*((s-c-d)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h10)) (Int.mul_pos h1 h10)) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos h4 h10)) (Int.mul_pos h5 h10)) (Int.mul_pos (by decide) (Int.mul_pos h7 h8)))
  · apply passLe paid hs ⟨0,0,2,0,0⟩ ⟨0,0,0,2,1⟩
    apply weakOf (g:=1) (y:=2*((-a+c)*(c)) + (-b+d)*(c) + 2*((s+a)*(c+d)) + (s+b)*(c) + (s-d)*(c) + 8*((s-c-d)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9)) (Int.mul_nonneg (Int.le_of_lt h1) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h11))) (Int.mul_nonneg (Int.le_of_lt h4) h9)) (Int.mul_nonneg (Int.le_of_lt h5) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9)))
  · apply passLt paid ⟨5,0,2,0,0⟩ ⟨0,7,0,1,4⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-a+c)) + 6*((-a+c)*(s+b-c-d)) + 6*((-a+c)*(s+a+b)) + 18*((-b+d)*(s+a+b)) + 12*((s+b-c-d)*(c+d)) + 6*((s+b)*(s+a+b)) + 6*((s-d)*(s+a+b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6)))
  · apply passLt paid ⟨0,0,0,0,2⟩ ⟨2,2,1,0,0⟩
    apply strictOf (g:=1) (y:=6*((-b+d)*(-a)) + 2*((-b+d)*(-a-d)) + 4*((s+a)*(-a)) + 2*((s+b-c-d)*(-a-d)) + 4*((s+b)*(-a)) + 2*((s+a+b)*(-a)) + 2*((-a)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h10))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h3 h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11)))
  · apply passLt paid ⟨5,0,0,0,2⟩ ⟨0,7,4,1,0⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-a+c)) + 6*((-a+c)*(s+b-c-d)) + 6*((-a+c)*(s+a+b)) + 18*((-b+d)*(s+b-c-d)) + 6*((s+b-c-d)*(s+b)) + 6*((s+b-c-d)*(s-d)) + 12*((s+a+b)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos (by decide) (Int.mul_pos h3 h5))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8)))
  · apply passLe paid hs ⟨0,0,2,0,0⟩ ⟨2,2,0,0,1⟩
    apply weakOf (g:=1) (y:=2*((-b+d)*(c)) + 6*((-b+d)*(c+d)) + 2*((s+b-c-d)*(c+d)) + 4*((s+b)*(c+d)) + 2*((s+a+b)*(c)) + 4*((s-c-d)*(c+d)) + 2*((-a)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11)))
  · apply passLt paid ⟨3,0,1,0,0⟩ ⟨0,3,0,1,3⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(s+b-c-d)) + 4*((-a+c)*(c)) + 10*((-b+d)*(s+a+b)) + 2*((s+a)*(s+a)) + 4*((s+b-c-d)*(c+d)) + 4*((s+b)*(s+a+b)) + 2*((s+b)*(c)) + 2*((s-d)*(s+a+b)) + 2*((-a-d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h10) h11)))
  · apply passLt paid ⟨2,0,1,0,0⟩ ⟨0,4,0,0,3⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+b-c-d)) + 4*((-a+c)*(s+b)) + 2*((-a+c)*(s+a+b)) + 2*((-b+d)*(-b+d)) + 12*((-b+d)*(s+a+b)) + 4*((s+a)*(s+a+b)) + 4*((s+b-c-d)*(c+d)) + 4*((s+b)*(s+a+b)) + 4*((-a-d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h1))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h10) h11)))
  · apply passLt paid ⟨2,0,0,0,1⟩ ⟨0,4,3,0,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+b-c-d)) + 4*((-a+c)*(s+b)) + 2*((-a+c)*(s+a+b)) + 2*((-b+d)*(-b+d)) + 12*((-b+d)*(s+b-c-d)) + 4*((s+b-c-d)*(s+b)) + 4*((s+b-c-d)*(s-c-d)) + 4*((s+a+b)*(-a)) + 4*((-a)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h1))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos (by decide) (Int.mul_pos h3 h7))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h9)))
  · apply passLt paid ⟨3,0,0,0,1⟩ ⟨0,3,3,1,0⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s+b-c-d)) + 2*((-a+c)*(s+a+b)) + 4*((-a+c)*(c)) + 10*((-b+d)*(s+b-c-d)) + 4*((s+b-c-d)*(s+b)) + 2*((s+b-c-d)*(s-d)) + 2*((s+b)*(-a-d)) + 4*((s+a+b)*(-a)) + 2*((s-c-d)*(s-c-d)) + 2*((-a)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos (by decide) (Int.mul_pos h3 h5))) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_pos (by decide) (Int.mul_pos h7 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h9)))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨0,2,0,0,1⟩
    apply strictOf (g:=1) (y:=(-a+c)*(s+b) + 3*((-b+d)*(s+a+b)) + (-b+d)*(c+d) + (s+b-c-d)*(c) + (s+b)*(s+b) + 3*((s+b)*(c+d)) + (s-d)*(s+a+b) + 3*((s-c-d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos h0 h4) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (Int.le_of_lt h1) h11)) (Int.mul_nonneg (Int.le_of_lt h3) h9)) (Int.mul_pos h4 h4)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos h5 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h11)))
  · apply passLt paid ⟨1,0,1,0,0⟩ ⟨0,1,0,1,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+b-c-d)) + 3*((-b+d)*(s+a+b)) + (-b+d)*(c) + 2*((s+b-c-d)*(c+d)) + (s+b)*(s+a+b) + (s+b)*(c) + (s-d)*(s+a+b) + 3*((s-d)*(c)) + 2*((-a)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (Int.le_of_lt h1) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos h4 h6)) (Int.mul_nonneg (Int.le_of_lt h4) h9)) (Int.mul_pos h5 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h9)))

def passT51010 (k : Nat) := (orders k).filter gateT51010
theorem countT51010k10 : (passT51010 10).length=38 := by decide +kernel
theorem countT51010k11 : (passT51010 11).length=65 := by decide +kernel
theorem countT51010k13 : (passT51010 13).length=141 := by decide +kernel
theorem countT51010k17 : (passT51010 17).length=474 := by decide +kernel
#print axioms wallsT51010

end Gate66
