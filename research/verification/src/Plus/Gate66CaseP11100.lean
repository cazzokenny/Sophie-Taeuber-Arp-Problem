import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP11100 (w : Five) : Bool :=
  Nat.blt (dot ⟨0,3,1,0,0⟩ w) (dot ⟨3,0,0,3,3⟩ w) &&
  Nat.blt (dot ⟨0,0,0,3,1⟩ w) (dot ⟨3,3,3,0,0⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,0⟩ w) (dot ⟨0,0,3,1,1⟩ w) &&
  Nat.blt (dot ⟨1,0,0,1,0⟩ w) (dot ⟨0,1,1,0,3⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,5⟩ w) (dot ⟨7,1,7,7,0⟩ w) &&
  Nat.blt (dot ⟨0,0,5,0,0⟩ w) (dot ⟨7,7,0,1,7⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,1⟩ w) (dot ⟨0,0,5,5,0⟩ w) &&
  Nat.blt (dot ⟨1,0,1,1,0⟩ w) (dot ⟨0,5,0,0,5⟩ w) &&
  Nat.blt (dot ⟨0,2,0,0,0⟩ w) (dot ⟨1,0,0,2,2⟩ w) &&
  Nat.blt (dot ⟨0,0,0,2,0⟩ w) (dot ⟨1,2,2,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨1,1,0,1,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,1⟩ w) (dot ⟨1,1,1,1,0⟩ w) &&
  Nat.blt (dot ⟨7,4,0,0,0⟩ w) (dot ⟨0,0,26,8,2⟩ w) &&
  Nat.blt (dot ⟨7,0,0,4,0⟩ w) (dot ⟨0,8,2,0,26⟩ w) &&
  Nat.blt (dot ⟨0,1,0,0,1⟩ w) (dot ⟨3,0,1,5,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,1,0⟩ w) (dot ⟨3,5,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,7,1,0,0⟩ w) (dot ⟨5,0,0,11,5⟩ w) &&
  Nat.blt (dot ⟨0,0,0,7,1⟩ w) (dot ⟨5,11,5,0,0⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,0⟩ w) (dot ⟨0,0,1,3,3⟩ w) &&
  Nat.blt (dot ⟨1,0,0,1,0⟩ w) (dot ⟨0,3,3,0,1⟩ w)

theorem wallsP11100 (h : gets k P1 ⟨true,true,false,false⟩ w) :
    gateP11100 w = true := by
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
  have h8 : 0<(-a) := by omega
  have h9 : 0<(-b) := by omega
  have h10 : 0≤(c) := by omega
  have h11 : 0≤(d) := by omega
  simp only [gateP11100,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨0,3,1,0,0⟩ ⟨3,0,0,3,3⟩
    apply strictOf (g:=1) (y:=8*((-a+c)*(-b)) + 4*((-b+d)*(c)) + 6*((s+a)*(-b)) + 4*((s+b)*(-b)) + 4*((s-d)*(s-c-d)) + 2*((s+a+b)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_pos (by decide) (Int.mul_pos h2 h9))) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h7))) (Int.mul_pos (by decide) (Int.mul_pos h6 h9)))
  · apply passLt paid ⟨0,0,0,3,1⟩ ⟨3,3,3,0,0⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(d)) + 4*((-b+d)*(-a)) + 6*((s-c)*(d)) + 4*((s+b)*(s+a+b)) + 6*((s-d)*(d)) + 2*((-a)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h11)) (Int.mul_pos (by decide) (Int.mul_pos h1 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11)))
  · apply passLt paid ⟨1,1,0,0,0⟩ ⟨0,0,3,1,1⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(s+a)) + 2*((-b+d)*(s-c)) + 2*((-b+d)*(s+a+b)) + 2*((-b+d)*(s-c-d)) + 4*((s-c)*(s-c)) + 4*((s+b)*(s-c-d)) + 4*((s-c-d)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h2)) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_pos (by decide) (Int.mul_pos h3 h3))) (Int.mul_pos (by decide) (Int.mul_pos h4 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))
  · apply passLt paid ⟨1,0,0,1,0⟩ ⟨0,1,1,0,3⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(s+a)) + 2*((-b+d)*(s-c)) + 2*((-b+d)*(s+a+b)) + 2*((-b+d)*(s-c-d)) + 4*((s+a)*(s+a)) + 4*((s-d)*(s+a+b)) + 4*((s+a+b)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h2)) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8)))
  · apply passLt paid ⟨0,0,0,0,5⟩ ⟨7,1,7,7,0⟩
    apply strictOf (g:=1) (y:=24*((-b+d)*(-a)) + 12*((s-c)*(s+b)) + 24*((s-d)*(-a)) + 6*((-b)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h8)) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8))) (Int.mul_pos (by decide) (Int.mul_pos h9 h9)))
  · apply passLt paid ⟨0,0,5,0,0⟩ ⟨7,7,0,1,7⟩
    apply strictOf (g:=1) (y:=24*((-b+d)*(c)) + 12*((s+a)*(s-d)) + 24*((s+b)*(c)) + 6*((d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10)) (Int.mul_pos (by decide) (Int.mul_pos h2 h5))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h11 h11)))
  · apply passLt paid ⟨1,1,0,0,1⟩ ⟨0,0,5,5,0⟩
    apply strictOf (g:=1) (y:=12*((s-c)*(s-c)) + 12*((s-d)*(-a)) + 12*((s-c-d)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h3 h3)) (Int.mul_pos (by decide) (Int.mul_pos h5 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))
  · apply passLt paid ⟨1,0,1,1,0⟩ ⟨0,5,0,0,5⟩
    apply strictOf (g:=1) (y:=12*((s+a)*(s+a)) + 12*((s+b)*(c)) + 12*((s+a+b)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h2 h2)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8)))
  · apply passLt paid ⟨0,2,0,0,0⟩ ⟨1,0,0,2,2⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(-b)) + 2*((-b+d)*(s+a)) + 2*((s+a)*(-b)) + 2*((s+b)*(s-c-d)) + 2*((s+b)*(-b)) + 2*((s-d)*(s-c-d)) + 2*((s-d)*(-b)) + 2*((s+a+b)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h9)) (Int.mul_pos (by decide) (Int.mul_pos h1 h2))) (Int.mul_pos (by decide) (Int.mul_pos h2 h9))) (Int.mul_pos (by decide) (Int.mul_pos h4 h7))) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h7))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_pos (by decide) (Int.mul_pos h6 h9)))
  · apply passLt paid ⟨0,0,0,2,0⟩ ⟨1,2,2,0,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(d)) + 2*((-b+d)*(s-c)) + 2*((s-c)*(d)) + 2*((s+b)*(s+a+b)) + 2*((s+b)*(d)) + 2*((s-d)*(s+a+b)) + 4*((s-d)*(d)) + 2*((-a)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h11)) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11)))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨1,1,0,1,1⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(c)) + 4*((s+b)*(c)) + 2*((s-d)*(s-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_pos (by decide) (Int.mul_pos h5 h5)))
  · apply passLt paid ⟨0,0,0,0,1⟩ ⟨1,1,1,1,0⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(-a)) + 2*((s+b)*(s+b)) + 4*((s-d)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h8)) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8)))
  · apply passLt paid ⟨7,4,0,0,0⟩ ⟨0,0,26,8,2⟩
    apply strictOf (g:=1) (y:=24*((-a+c)*(s-c-d)) + 24*((-b+d)*(s-c)) + 6*((-b+d)*(s+a+b)) + 6*((-b+d)*(s-c-d)) + 12*((s+a)*(s-c)) + 24*((s-c)*(s-c)) + 12*((s-c)*(s+a+b)) + 12*((s+b)*(s-c-d)) + 12*((s+b)*(-a)) + 12*((s-c-d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h7)) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_pos (by decide) (Int.mul_pos h2 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h6))) (Int.mul_pos (by decide) (Int.mul_pos h4 h7))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h11)))
  · apply passLt paid ⟨7,0,0,4,0⟩ ⟨0,8,2,0,26⟩
    apply strictOf (g:=1) (y:=24*((-a+c)*(s+a+b)) + 12*((-b+d)*(s+a)) + 6*((-b+d)*(s+a+b)) + 6*((-b+d)*(s-c-d)) + 24*((s+a)*(s+a)) + 24*((s+a)*(s-c)) + 12*((s+a)*(-b)) + 12*((s-d)*(s+a+b)) + 12*((s-d)*(c)) + 12*((s+a+b)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_pos (by decide) (Int.mul_pos h1 h2))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_pos (by decide) (Int.mul_pos h2 h3))) (Int.mul_pos (by decide) (Int.mul_pos h2 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_pos (by decide) (Int.mul_pos h6 h9)))
  · apply passLt paid ⟨0,1,0,0,1⟩ ⟨3,0,1,5,0⟩
    apply strictOf (g:=1) (y:=8*((-a+c)*(-b)) + 4*((-b+d)*(-a)) + 4*((s+b)*(-a)) + 4*((s-d)*(s-c-d)) + 8*((s-d)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h9)) (Int.mul_pos (by decide) (Int.mul_pos h1 h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_pos (by decide) (Int.mul_pos h5 h7))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8)))
  · apply passLt paid ⟨0,0,1,1,0⟩ ⟨3,5,0,0,1⟩
    apply strictOf (g:=1) (y:=8*((-a+c)*(d)) + 4*((-b+d)*(c)) + 4*((s+b)*(s+a+b)) + 8*((s+b)*(c)) + 4*((s-d)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h11)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10)))
  · apply passLt paid ⟨0,7,1,0,0⟩ ⟨5,0,0,11,5⟩
    apply strictOf (g:=1) (y:=24*((-a+c)*(-b)) + 12*((s+a)*(-b)) + 12*((s-d)*(s-c-d)) + 12*((s-d)*(-a)) + 12*((s+a+b)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h9)) (Int.mul_pos (by decide) (Int.mul_pos h2 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h7))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8))) (Int.mul_pos (by decide) (Int.mul_pos h6 h9)))
  · apply passLt paid ⟨0,0,0,7,1⟩ ⟨5,11,5,0,0⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(d)) + 12*((s-c)*(d)) + 12*((s+b)*(s+a+b)) + 12*((s+b)*(c)) + 12*((s-d)*(d)) + 12*((-a)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h11)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11)))
  · apply passLt paid ⟨1,1,0,0,0⟩ ⟨0,0,1,3,3⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s-c-d)) + 4*((-b+d)*(s+a)) + 4*((s+a)*(s-c)) + 4*((s-c)*(s-c-d)) + 2*((s-d)*(s-d)) + 4*((s-d)*(c)) + 4*((s+a+b)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h7)) (Int.mul_pos (by decide) (Int.mul_pos h1 h2))) (Int.mul_pos (by decide) (Int.mul_pos h2 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h7))) (Int.mul_pos (by decide) (Int.mul_pos h5 h5))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_pos (by decide) (Int.mul_pos h6 h9)))
  · apply passLt paid ⟨1,0,0,1,0⟩ ⟨0,3,3,0,1⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(s-c)) + 2*((-b+d)*(s+a+b)) + 4*((-b+d)*(s-c-d)) + 4*((s+a)*(d)) + 4*((s+b)*(s+b)) + 2*((s+b)*(-a)) + 6*((s-d)*(s+a+b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h3)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6)))

def passP11100 (k : Nat) := (orders k).filter gateP11100
theorem countP11100k10 : (passP11100 10).length=70 := by decide +kernel
theorem countP11100k11 : (passP11100 11).length=126 := by decide +kernel
theorem countP11100k13 : (passP11100 13).length=250 := by decide +kernel
theorem countP11100k17 : (passP11100 17).length=861 := by decide +kernel
#print axioms wallsP11100

end Gate66
