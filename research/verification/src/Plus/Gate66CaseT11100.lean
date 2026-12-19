import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT11100 (w : Five) : Bool :=
  Nat.blt (dot ⟨1,0,1,1,0⟩ w) (dot ⟨0,3,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨1,1,0,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,5,1⟩ w) (dot ⟨3,5,5,0,0⟩ w) &&
  Nat.blt (dot ⟨5,0,0,0,0⟩ w) (dot ⟨0,7,1,1,1⟩ w) &&
  Nat.blt (dot ⟨0,1,0,0,0⟩ w) (dot ⟨1,0,1,1,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,5⟩ w) (dot ⟨7,1,7,7,0⟩ w) &&
  Nat.blt (dot ⟨11,0,5,5,0⟩ w) (dot ⟨0,13,0,0,19⟩ w) &&
  Nat.blt (dot ⟨0,5,0,0,0⟩ w) (dot ⟨7,0,1,7,7⟩ w) &&
  Nat.blt (dot ⟨5,0,0,0,2⟩ w) (dot ⟨0,7,4,7,0⟩ w) &&
  Nat.blt (dot ⟨1,0,1,0,0⟩ w) (dot ⟨0,2,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,11,5,0⟩ w) (dot ⟨13,13,0,0,1⟩ w) &&
  Nat.blt (dot ⟨1,0,1,1,0⟩ w) (dot ⟨0,2,0,0,2⟩ w) &&
  Nat.blt (dot ⟨0,1,1,0,0⟩ w) (dot ⟨5,0,0,1,3⟩ w) &&
  Nat.blt (dot ⟨0,0,3,0,1⟩ w) (dot ⟨3,3,0,3,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,1,0⟩ w) (dot ⟨0,1,1,0,3⟩ w) &&
  Nat.blt (dot ⟨0,0,0,5,0⟩ w) (dot ⟨1,7,1,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,3,1⟩ w) (dot ⟨3,3,3,0,0⟩ w) &&
  Nat.blt (dot ⟨17,0,0,0,5⟩ w) (dot ⟨0,25,25,7,0⟩ w) &&
  Nat.blt (dot ⟨0,0,5,0,2⟩ w) (dot ⟨7,4,0,7,0⟩ w) &&
  Nat.blt (dot ⟨5,0,0,0,2⟩ w) (dot ⟨0,10,1,10,0⟩ w) &&
  Nat.blt (dot ⟨0,0,5,0,0⟩ w) (dot ⟨13,1,0,7,1⟩ w)

theorem wallsT11100 (h : gets k T1 ⟨true,true,false,false⟩ w) :
    gateT11100 w = true := by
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
  have h11 : 0≤(c+d) := by omega
  simp only [gateT11100,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨1,0,1,1,0⟩ ⟨0,3,0,0,1⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(s+a+b)) + 4*((s+b-c-d)*(c+d)) + 2*((s+b)*(s+b)) + 4*((s+b)*(c+d)) + 4*((s-d)*(s+a+b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6)))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨1,1,0,0,0⟩
    apply strictOf (g:=1) (y:=(-a+c)*(-b+d) + (-a+c)*(s+a+b) + (-a+c)*(s-c-d) + 2*((-b+d)*(c+d)) + (s+b-c-d)*(c+d) + (s+b)*(c+d) + (s+a+b)*(s+a+b) + 2*((-a)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos h0 h1) (Int.mul_pos h0 h6)) (Int.mul_pos h0 h7)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_nonneg (Int.le_of_lt h3) h11)) (Int.mul_nonneg (Int.le_of_lt h4) h11)) (Int.mul_pos h6 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11)))
  · apply passLt paid ⟨0,0,0,5,1⟩ ⟨3,5,5,0,0⟩
    apply strictOf (g:=1) (y:=14*((-a+c)*(d)) + 4*((-b+d)*(s+b-c-d)) + 6*((-b+d)*(d)) + 8*((s+b)*(s+a+b)) + 2*((s+b)*(d)) + 14*((s-c-d)*(d)) + 2*((-a)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10)) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h10)))
  · apply passLt paid ⟨5,0,0,0,0⟩ ⟨0,7,1,1,1⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-a+c)) + 12*((-a+c)*(s+b-c-d)) + 12*((-b+d)*(s+b-c-d)) + 6*((-b+d)*(s+a+b)) + 12*((s+b)*(s+a+b)) + 6*((s-d)*(s+a+b)) + 6*((s+a+b)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8)))
  · apply passLt paid ⟨0,1,0,0,0⟩ ⟨1,0,1,1,1⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(-b)) + 2*((s+b)*(-b)) + 2*((s-d)*(-b)) + 2*((s-c-d)*(s-c-d)) + 4*((-b)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h9)) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_pos (by decide) (Int.mul_pos h7 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h9) h11)))
  · apply passLt paid ⟨0,0,0,0,5⟩ ⟨7,1,7,7,0⟩
    apply strictOf (g:=1) (y:=24*((-b+d)*(-a)) + 6*((s+b-c-d)*(s+b-c-d)) + 24*((s-d)*(-a)) + 6*((-b)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h8)) (Int.mul_pos (by decide) (Int.mul_pos h3 h3))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8))) (Int.mul_pos (by decide) (Int.mul_pos h9 h9)))
  · apply passLt paid ⟨11,0,5,5,0⟩ ⟨0,13,0,0,19⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-a+c)) + 24*((-a+c)*(s+a+b)) + 36*((-b+d)*(s+a+b)) + 24*((s+a)*(s+a)) + 12*((s+a)*(s-c-d)) + 24*((s+b-c-d)*(c+d)) + 6*((s+b)*(s+a+b)) + 12*((s-d)*(s+a+b)) + 6*((s+a+b)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_pos (by decide) (Int.mul_pos h2 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8)))
  · apply passLt paid ⟨0,5,0,0,0⟩ ⟨7,0,1,7,7⟩
    apply strictOf (g:=1) (y:=12*((-b+d)*(-b)) + 12*((s+b)*(-b)) + 12*((s-d)*(s-c-d)) + 12*((s-d)*(-b)) + 24*((-b)*(c+d)) + 6*((c+d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h9)) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h7))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h9) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h11 h11)))
  · apply passLt paid ⟨5,0,0,0,2⟩ ⟨0,7,4,7,0⟩
    apply strictOf (g:=2) (y:=12*((-a+c)*(-a+c)) + 24*((-a+c)*(s+b-c-d)) + 12*((-a+c)*(s-d)) + 33*((-b+d)*(s+b-c-d)) + 3*((s+b-c-d)*(s+b)) + 9*((s+b-c-d)*(s-d)) + 6*((s+b-c-d)*(s-c-d)) + 24*((s+b)*(s+a+b)) + 12*((s-d)*(-a)) + 12*((s+a+b)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_pos (by decide) (Int.mul_pos h0 h5))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos (by decide) (Int.mul_pos h3 h5))) (Int.mul_pos (by decide) (Int.mul_pos h3 h7))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8)))
  · apply passLt paid ⟨1,0,1,0,0⟩ ⟨0,2,0,0,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+b)) + 4*((-b+d)*(s+a+b)) + 3*((s+b-c-d)*(c+d)) + 2*((s+b)*(s+a+b)) + (s+b)*(c+d) + (s-d)*(s-d) + 2*((s-d)*(s+a+b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h4)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (Int.le_of_lt h4) h11)) (Int.mul_pos h5 h5)) (Int.mul_pos (by decide) (Int.mul_pos h5 h6)))
  · apply passLt paid ⟨0,0,11,5,0⟩ ⟨13,13,0,0,1⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(-b+d)) + 12*((-a+c)*(s+a+b)) + 6*((-a+c)*(d)) + 30*((-b+d)*(c+d)) + 18*((s+b-c-d)*(c+d)) + 12*((s+b)*(c+d)) + 12*((s+a+b)*(s+a+b)) + 6*((s-c-d)*(c+d)) + 6*((-a)*(d)) + 12*((-a)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos (by decide) (Int.mul_pos h6 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11)))
  · apply passLt paid ⟨1,0,1,1,0⟩ ⟨0,2,0,0,2⟩
    apply strictOf (g:=1) (y:=3*((-b+d)*(s+a+b)) + 3*((s+a)*(s+a)) + 3*((s+b-c-d)*(c+d)) + 3*((s+b)*(c+d)) + 3*((s-d)*(s+a+b)) + 3*((s+a+b)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8)))
  · apply passLt paid ⟨0,1,1,0,0⟩ ⟨5,0,0,1,3⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(-b+d)) + 7*((-b+d)*(-b)) + 8*((-b+d)*(c+d)) + 4*((s+a)*(s-d)) + 5*((s+b)*(-b)) + 3*((s-d)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h5))) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9)))
  · apply passLt paid ⟨0,0,3,0,1⟩ ⟨3,3,0,3,0⟩
    apply strictOf (g:=1) (y:=3*((-a+c)*(-b+d)) + 3*((-a+c)*(s+b)) + 3*((-a+c)*(s-d)) + 6*((-a+c)*(s-c-d)) + 4*((s+a)*(-a)) + 4*((s+a+b)*(s+a+b)) + 6*((-a)*(c+d)) + 6*((d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_pos (by decide) (Int.mul_pos h0 h5))) (Int.mul_pos (by decide) (Int.mul_pos h0 h7))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h6 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h11)))
  · apply passLt paid ⟨1,0,0,1,0⟩ ⟨0,1,1,0,3⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(s+a)) + 4*((-b+d)*(s+b-c-d)) + 4*((s+a)*(s+a)) + 4*((s-d)*(s+a+b)) + 4*((s+a+b)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h2)) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8)))
  · apply passLt paid ⟨0,0,0,5,0⟩ ⟨1,7,1,0,1⟩
    apply strictOf (g:=1) (y:=3*((-b+d)*(d)) + 6*((s+b-c-d)*(c+d)) + 15*((s+b)*(d)) + 6*((s+b)*(c+d)) + 12*((s-d)*(s+a+b)) + 9*((s-d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10)))
  · apply passLt paid ⟨0,0,0,3,1⟩ ⟨3,3,3,0,0⟩
    apply strictOf (g:=1) (y:=8*((-a+c)*(d)) + 4*((-b+d)*(-a)) + 3*((-b+d)*(d)) + 4*((s+b)*(s+a+b)) + 3*((s+b)*(d)) + (s-d)*(d) + 8*((s-c-d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10)) (Int.mul_pos (by decide) (Int.mul_pos h1 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (Int.le_of_lt h5) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))
  · apply passLt paid ⟨17,0,0,0,5⟩ ⟨0,25,25,7,0⟩
    apply strictOf (g:=1) (y:=24*((-a+c)*(-a+c)) + 24*((-a+c)*(s+b-c-d)) + 24*((-a+c)*(s+a+b)) + 66*((-b+d)*(s+b-c-d)) + 24*((s+a)*(d)) + 30*((s+b-c-d)*(s+b)) + 18*((s+b-c-d)*(s-d)) + 24*((s+b)*(s+a+b)) + 12*((s-c-d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h10))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos (by decide) (Int.mul_pos h3 h5))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))
  · apply passLt paid ⟨0,0,5,0,2⟩ ⟨7,4,0,7,0⟩
    apply strictOf (g:=2) (y:=15*((-a+c)*(-b+d)) + 15*((-a+c)*(s+b)) + 15*((-a+c)*(s-d)) + 18*((-a+c)*(s-c-d)) + 12*((s+b-c-d)*(s+a+b)) + 24*((-a)*(-b)) + 6*((-a)*(c+d)) + 6*((-b)*(-b)) + 30*((d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_pos (by decide) (Int.mul_pos h0 h5))) (Int.mul_pos (by decide) (Int.mul_pos h0 h7))) (Int.mul_pos (by decide) (Int.mul_pos h3 h6))) (Int.mul_pos (by decide) (Int.mul_pos h8 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11))) (Int.mul_pos (by decide) (Int.mul_pos h9 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h11)))
  · apply passLt paid ⟨5,0,0,0,2⟩ ⟨0,10,1,10,0⟩
    apply strictOf (g:=2) (y:=12*((-a+c)*(s+b-c-d)) + 30*((-a+c)*(s+b)) + 30*((-a+c)*(s-d)) + 6*((-a+c)*(s-c-d)) + 27*((-b+d)*(s+b-c-d)) + 18*((s+a)*(s+b-c-d)) + 9*((s+b-c-d)*(s+b)) + 15*((s+b-c-d)*(s-d)) + 12*((s+b)*(s+a+b)) + 30*((s+a+b)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_pos (by decide) (Int.mul_pos h0 h5))) (Int.mul_pos (by decide) (Int.mul_pos h0 h7))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h2 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos (by decide) (Int.mul_pos h3 h5))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h10)))
  · apply passLt paid ⟨0,0,5,0,0⟩ ⟨13,1,0,7,1⟩
    apply strictOf (g:=1) (y:=15*((-a+c)*(-b+d)) + 3*((-a+c)*(s+b)) + 3*((-a+c)*(s-d)) + 6*((-a+c)*(s-c-d)) + 12*((-b+d)*(-b)) + 12*((-b+d)*(c+d)) + 6*((s-d)*(s-d)) + 12*((-a)*(-b)) + 6*((-a)*(c+d)) + 6*((d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_pos (by decide) (Int.mul_pos h0 h5))) (Int.mul_pos (by decide) (Int.mul_pos h0 h7))) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h5))) (Int.mul_pos (by decide) (Int.mul_pos h8 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h11)))

def passT11100 (k : Nat) := (orders k).filter gateT11100
theorem countT11100k10 : (passT11100 10).length=44 := by decide +kernel
theorem countT11100k11 : (passT11100 11).length=76 := by decide +kernel
theorem countT11100k13 : (passT11100 13).length=172 := by decide +kernel
theorem countT11100k17 : (passT11100 17).length=540 := by decide +kernel
#print axioms wallsT11100

end Gate66
