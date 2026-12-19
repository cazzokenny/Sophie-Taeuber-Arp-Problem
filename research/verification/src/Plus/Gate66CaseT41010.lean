import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT41010 (w : Five) : Bool :=
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨0,0,0,2,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,0,1⟩ w) (dot ⟨0,1,1,1,0⟩ w) &&
  Nat.blt (dot ⟨5,0,2,0,0⟩ w) (dot ⟨0,7,0,1,4⟩ w) &&
  Nat.blt (dot ⟨0,1,0,0,3⟩ w) (dot ⟨1,0,1,5,0⟩ w) &&
  Nat.blt (dot ⟨0,0,2,0,0⟩ w) (dot ⟨2,2,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨0,0,0,1,1⟩ w) &&
  Nat.blt (dot ⟨0,1,0,0,0⟩ w) (dot ⟨1,0,1,1,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,3⟩ w) (dot ⟨0,0,1,4,0⟩ w) &&
  Nat.blt (dot ⟨5,0,0,0,1⟩ w) (dot ⟨0,7,3,1,0⟩ w) &&
  Nat.blt (dot ⟨3,0,1,0,0⟩ w) (dot ⟨0,3,0,1,3⟩ w) &&
  Nat.blt (dot ⟨2,0,1,0,0⟩ w) (dot ⟨0,4,0,0,3⟩ w) &&
  Nat.blt (dot ⟨0,1,0,0,3⟩ w) (dot ⟨3,0,3,3,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,0,0⟩ w) (dot ⟨0,2,1,0,0⟩ w) &&
  Nat.blt (dot ⟨1,0,5,0,0⟩ w) (dot ⟨0,1,0,5,3⟩ w) &&
  Nat.blt (dot ⟨0,1,0,0,0⟩ w) (dot ⟨2,0,0,1,2⟩ w) &&
  Nat.blt (dot ⟨0,1,1,0,0⟩ w) (dot ⟨1,0,0,3,1⟩ w)

theorem wallsT41010 (h : gets k T4 ⟨true,false,true,false⟩ w) :
    gateT41010 w = true := by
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
  have h8 : 0<(-b) := by omega
  have h9 : 0≤(c) := by omega
  have h10 : 0<(-a-d) := by omega
  have h11 : 0≤(c+d) := by omega
  simp only [gateT41010,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨0,0,0,2,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s-d)) + (-b+d)*(c) + 2*((s+a)*(-a-d)) + (s+b)*(c) + (s-d)*(c) + 4*((s-c-d)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_nonneg (Int.le_of_lt h1) h9)) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_nonneg (Int.le_of_lt h4) h9)) (Int.mul_nonneg (Int.le_of_lt h5) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9)))
  · apply passLt paid ⟨1,0,0,0,1⟩ ⟨0,1,1,1,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+b-c-d)) + 2*((-a+c)*(s+a+b)) + 2*((-a+c)*(c)) + 2*((-b+d)*(s+b-c-d)) + 2*((-b+d)*(-a-d)) + 2*((s+a)*(s+b-c-d)) + 2*((s+b-c-d)*(s+b)) + 2*((s-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h1 h10))) (Int.mul_pos (by decide) (Int.mul_pos h2 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10)))
  · apply passLt paid ⟨5,0,2,0,0⟩ ⟨0,7,0,1,4⟩
    apply strictOf (g:=2) (y:=12*((-a+c)*(-a+c)) + 12*((-a+c)*(s+b-c-d)) + 12*((-a+c)*(s+a+b)) + 33*((-b+d)*(s+a+b)) + 6*((s+a)*(s+a+b)) + 24*((s+b-c-d)*(c+d)) + 15*((s+b)*(s+a+b)) + 9*((s-d)*(s+a+b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6)))
  · apply passLt paid ⟨0,1,0,0,3⟩ ⟨1,0,1,5,0⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-b)) + 2*((-b+d)*(-b)) + 3*((-b+d)*(-a-d)) + 10*((s+a)*(-a-d)) + 2*((s+b-c-d)*(c)) + 5*((s+b)*(-a-d)) + 2*((s-d)*(c)) + 5*((s-d)*(-a-d)) + 2*((s+a+b)*(s+a+b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h8))) (Int.mul_pos (by decide) (Int.mul_pos h1 h10))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h9))) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10))) (Int.mul_pos (by decide) (Int.mul_pos h6 h6)))
  · apply passLt paid ⟨0,0,2,0,0⟩ ⟨2,2,0,0,1⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(c)) + 8*((-b+d)*(c+d)) + 4*((s+b-c-d)*(c+d)) + 4*((s+b)*(c+d)) + (s+a+b)*(s+a+b) + 2*((s+a+b)*(c)) + 2*((s-c-d)*(c+d)) + 2*((-a-d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos h6 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h10) h11)))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨0,0,0,1,1⟩
    apply strictOf (g:=2) (y:=2*((-a+c)*(c)) + 2*((-b+d)*(s+a)) + (-b+d)*(c) + 2*((s+a)*(c+d)) + (s+b)*(c) + (s-d)*(c) + 2*((s+a+b)*(-b)) + 8*((s-c-d)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9)) (Int.mul_pos (by decide) (Int.mul_pos h1 h2))) (Int.mul_nonneg (Int.le_of_lt h1) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h11))) (Int.mul_nonneg (Int.le_of_lt h4) h9)) (Int.mul_nonneg (Int.le_of_lt h5) h9)) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9)))
  · apply passLt paid ⟨0,1,0,0,0⟩ ⟨1,0,1,1,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-b)) + 2*((-b+d)*(-b)) + 2*((s+a)*(-b)) + 2*((s+b)*(-b)) + 2*((s-c-d)*(s-c-d)) + 2*((-b)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_pos (by decide) (Int.mul_pos h7 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11)))
  · apply passLt paid ⟨0,0,0,0,3⟩ ⟨0,0,1,4,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s-d)) + 2*((-a+c)*(s-c-d)) + 2*((-a+c)*(-a-d)) + 2*((-b+d)*(-a-d)) + 12*((s+a)*(-a-d)) + 2*((s+b)*(-a-d)) + 2*((s-d)*(-a-d)) + 3*((s+a+b)*(s+a+b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_pos (by decide) (Int.mul_pos h0 h7))) (Int.mul_pos (by decide) (Int.mul_pos h0 h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h10))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10))) (Int.mul_pos (by decide) (Int.mul_pos h6 h6)))
  · apply passLt paid ⟨5,0,0,0,1⟩ ⟨0,7,3,1,0⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-a+c)) + 8*((-a+c)*(s+b-c-d)) + 8*((-a+c)*(s+a+b)) + 14*((-b+d)*(s+b-c-d)) + 4*((-b+d)*(s+a+b)) + 4*((s+a)*(s+b-c-d)) + 6*((s+b-c-d)*(s+b)) + 2*((s+b-c-d)*(s-d)) + 8*((s+b)*(s+a+b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos (by decide) (Int.mul_pos h3 h5))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6)))
  · apply passLt paid ⟨3,0,1,0,0⟩ ⟨0,3,0,1,3⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(s+b-c-d)) + 4*((-a+c)*(c)) + 10*((-b+d)*(s+a+b)) + 2*((s+a)*(s+a)) + 4*((s+b-c-d)*(c+d)) + 4*((s+b)*(s+a+b)) + 2*((s+b)*(c)) + 2*((s-d)*(s+a+b)) + 2*((-a-d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h10) h11)))
  · apply passLt paid ⟨2,0,1,0,0⟩ ⟨0,4,0,0,3⟩
    apply strictOf (g:=2) (y:=4*((-a+c)*(s+b-c-d)) + 8*((-a+c)*(s+b)) + 3*((-a+c)*(s+a+b)) + 4*((-b+d)*(-b+d)) + 23*((-b+d)*(s+a+b)) + 9*((s+a)*(s+a+b)) + 9*((s+b-c-d)*(c+d)) + 9*((s+b)*(s+a+b)) + (c)*(c+d) + 7*((-a-d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h1))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg h9 h11)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h10) h11)))
  · apply passLt paid ⟨0,1,0,0,3⟩ ⟨3,0,3,3,0⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(-b)) + 6*((-b+d)*(-b+d)) + 10*((-b+d)*(-a-d)) + 6*((s+a)*(-a-d)) + 4*((s+b-c-d)*(s-c-d)) + 2*((s+b)*(-a-d)) + 4*((s-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h1))) (Int.mul_pos (by decide) (Int.mul_pos h1 h10))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h3 h7))) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10)))
  · apply passLt paid ⟨1,0,0,0,0⟩ ⟨0,2,1,0,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+b)) + (-b+d)*(-b+d) + 5*((-b+d)*(s+b-c-d)) + 2*((-b+d)*(s+a+b)) + (s+b-c-d)*(s+b) + (s+b-c-d)*(s-d) + 4*((s+b)*(s+a+b)) + 2*((s+b)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h4)) (Int.mul_pos h1 h1)) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos h3 h4)) (Int.mul_pos h3 h5)) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h4 h10)))
  · apply passLt paid ⟨1,0,5,0,0⟩ ⟨0,1,0,5,3⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s+a+b)) + 4*((-a+c)*(c)) + 4*((-b+d)*(s+a+b)) + 2*((-b+d)*(c)) + 2*((s+b)*(c)) + 2*((s-d)*(c)) + 4*((s-d)*(c+d)) + 20*((s-c-d)*(c)) + 2*((-a-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9))) (Int.mul_pos (by decide) (Int.mul_pos h10 h10)))
  · apply passLt paid ⟨0,1,0,0,0⟩ ⟨2,0,0,1,2⟩
    apply strictOf (g:=2) (y:=4*((-a+c)*(-b)) + 7*((-b+d)*(-b)) + 2*((-b+d)*(c)) + 6*((-b+d)*(c+d)) + 2*((s+a)*(s+a)) + 4*((s+a)*(-b)) + 7*((s+b)*(-b)) + (s-d)*(-b))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_pos h5 h8))
  · apply passLt paid ⟨0,1,1,0,0⟩ ⟨1,0,0,3,1⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(-b)) + 4*((s+a)*(-b)) + 2*((s+a)*(-a-d)) + 4*((s+b)*(c)) + 2*((s-d)*(-a-d)) + 4*((s-c-d)*(c)) + 4*((-b)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h8)) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11)))

def passT41010 (k : Nat) := (orders k).filter gateT41010
theorem countT41010k10 : (passT41010 10).length=37 := by decide +kernel
theorem countT41010k11 : (passT41010 11).length=69 := by decide +kernel
theorem countT41010k13 : (passT41010 13).length=149 := by decide +kernel
theorem countT41010k17 : (passT41010 17).length=504 := by decide +kernel
#print axioms wallsT41010

end Gate66
