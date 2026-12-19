import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT31100 (w : Five) : Bool :=
  Nat.blt (dot ⟨1,0,1,1,0⟩ w) (dot ⟨0,3,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨0,0,0,1,1⟩ w) &&
  Nat.blt (dot ⟨2,0,0,0,0⟩ w) (dot ⟨0,2,1,1,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,5⟩ w) (dot ⟨7,1,7,7,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,1,0⟩ w) (dot ⟨0,1,0,0,3⟩ w) &&
  Nat.blt (dot ⟨0,1,0,0,0⟩ w) (dot ⟨1,0,1,1,1⟩ w) &&
  Nat.blt (dot ⟨0,0,7,1,0⟩ w) (dot ⟨8,8,0,0,2⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,1⟩ w) (dot ⟨1,1,1,1,0⟩ w) &&
  Nat.blt (dot ⟨1,0,1,0,0⟩ w) (dot ⟨0,1,0,0,2⟩ w) &&
  Nat.blt (dot ⟨1,0,4,0,0⟩ w) (dot ⟨0,1,0,5,3⟩ w) &&
  Nat.blt (dot ⟨3,0,0,0,1⟩ w) (dot ⟨0,3,3,3,0⟩ w) &&
  Nat.blt (dot ⟨3,0,0,0,1⟩ w) (dot ⟨0,5,5,1,0⟩ w) &&
  Nat.blt (dot ⟨0,1,0,0,0⟩ w) (dot ⟨2,0,0,1,2⟩ w) &&
  Nat.ble (dot ⟨0,0,2,0,0⟩ w) (dot ⟨1,1,0,1,1⟩ w) &&
  Nat.blt (dot ⟨1,0,1,0,0⟩ w) (dot ⟨0,1,0,1,1⟩ w) &&
  Nat.blt (dot ⟨2,0,1,1,0⟩ w) (dot ⟨0,2,0,0,4⟩ w) &&
  Nat.blt (dot ⟨0,0,5,1,0⟩ w) (dot ⟨7,7,0,0,1⟩ w)

theorem wallsT31100 (h : gets k T3 ⟨true,true,false,false⟩ w) :
    gateT31100 w = true := by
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
  have h9 : 0<(-b) := by omega
  have h10 : 0≤(c) := by omega
  have h11 : 0≤(c+d) := by omega
  simp only [gateT31100,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨1,0,1,1,0⟩ ⟨0,3,0,0,1⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(s+a+b)) + 4*((s+b-c-d)*(c+d)) + 2*((s+b)*(s+b)) + 4*((s+b)*(c+d)) + 4*((s-d)*(s+a+b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6)))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨0,0,0,1,1⟩
    apply strictOf (g:=2) (y:=2*((-b+d)*(s+a)) + (-b+d)*(c) + 2*((s+a)*(c+d)) + (s+b)*(c) + 3*((s-d)*(c)) + 2*((s+a+b)*(-b)) + 6*((s-c-d)*(c)) + 2*((-a)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h2)) (Int.mul_nonneg (Int.le_of_lt h1) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h11))) (Int.mul_nonneg (Int.le_of_lt h4) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_pos (by decide) (Int.mul_pos h6 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h10)))
  · apply passLt paid ⟨2,0,0,0,0⟩ ⟨0,2,1,1,0⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s+b-c-d)) + 3*((-a+c)*(c)) + 5*((-b+d)*(s+b-c-d)) + 2*((-b+d)*(s+a+b)) + 3*((s+b-c-d)*(s+b)) + (s+b-c-d)*(s-d) + 2*((s+b)*(s+a+b)) + 2*((s+b)*(c)) + (-a)*(c))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos h3 h5)) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (Int.le_of_lt h8) h10))
  · apply passLt paid ⟨0,0,0,0,5⟩ ⟨7,1,7,7,0⟩
    apply strictOf (g:=1) (y:=24*((-b+d)*(-a)) + 6*((s+b-c-d)*(s+b-c-d)) + 24*((s-d)*(-a)) + 6*((-b)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h8)) (Int.mul_pos (by decide) (Int.mul_pos h3 h3))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8))) (Int.mul_pos (by decide) (Int.mul_pos h9 h9)))
  · apply passLt paid ⟨1,0,0,1,0⟩ ⟨0,1,0,0,3⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+a+b)) + 2*((-b+d)*(s+a)) + 2*((-b+d)*(s+b-c-d)) + 2*((-b+d)*(s+a+b)) + 4*((s+a)*(s+a)) + 2*((s+a)*(s-c-d)) + 2*((s-d)*(s+a+b)) + 2*((s+a+b)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_pos (by decide) (Int.mul_pos h1 h2))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_pos (by decide) (Int.mul_pos h2 h7))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8)))
  · apply passLt paid ⟨0,1,0,0,0⟩ ⟨1,0,1,1,1⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(-b)) + 2*((s+b)*(-b)) + 2*((s-d)*(-b)) + 2*((s-c-d)*(s-c-d)) + 4*((-b)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h9)) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_pos (by decide) (Int.mul_pos h7 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h9) h11)))
  · apply passLt paid ⟨0,0,7,1,0⟩ ⟨8,8,0,0,2⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-b+d)) + 6*((-a+c)*(s+a+b)) + 3*((-b+d)*(c)) + 21*((-b+d)*(c+d)) + 3*((s+a)*(c)) + 12*((s+b-c-d)*(c+d)) + 9*((s+b)*(c+d)) + 6*((s+a+b)*(s+a+b)) + 3*((s+a+b)*(c)) + 9*((s-c-d)*(c+d)) + 12*((-a)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos (by decide) (Int.mul_pos h6 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11)))
  · apply passLt paid ⟨0,0,0,0,1⟩ ⟨1,1,1,1,0⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(-a)) + 2*((s+b)*(s+b)) + 4*((s-d)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h8)) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8)))
  · apply passLt paid ⟨1,0,1,0,0⟩ ⟨0,1,0,0,2⟩
    apply strictOf (g:=1) (y:=3*((-b+d)*(s+a+b)) + 3*((s+a)*(s+a)) + 2*((s+b-c-d)*(c+d)) + 2*((s+b)*(c)) + (s-d)*(s+a+b) + (s-d)*(c) + 3*((s+a+b)*(-a)) + (s-c-d)*(c))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_pos h5 h6)) (Int.mul_nonneg (Int.le_of_lt h5) h10)) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_nonneg (Int.le_of_lt h7) h10))
  · apply passLt paid ⟨1,0,4,0,0⟩ ⟨0,1,0,5,3⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s+b-c-d)) + 7*((-a+c)*(c)) + 4*((-b+d)*(s+a+b)) + (-b+d)*(c) + 4*((s+a)*(c+d)) + (s+b)*(c) + 2*((s-d)*(c+d)) + 17*((s-c-d)*(c)) + (-a)*(c))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (Int.le_of_lt h1) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h11))) (Int.mul_nonneg (Int.le_of_lt h4) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10))) (Int.mul_nonneg (Int.le_of_lt h8) h10))
  · apply passLt paid ⟨3,0,0,0,1⟩ ⟨0,3,3,3,0⟩
    apply strictOf (g:=1) (y:=8*((-a+c)*(s+b-c-d)) + 6*((-a+c)*(c)) + 9*((-b+d)*(s+b-c-d)) + 3*((s+b-c-d)*(s+b)) + (s+b-c-d)*(s-d) + 2*((s+b-c-d)*(s-c-d)) + 4*((s+b)*(s+a+b)) + 4*((s-d)*(-a)) + 2*((-a)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos h3 h5)) (Int.mul_pos (by decide) (Int.mul_pos h3 h7))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h10)))
  · apply passLt paid ⟨3,0,0,0,1⟩ ⟨0,5,5,1,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+b-c-d)) + 2*((-a+c)*(s+b)) + 4*((-b+d)*(-b+d)) + 18*((-b+d)*(s+b-c-d)) + 12*((s+b-c-d)*(s+b)) + 6*((s+b-c-d)*(s-c-d)) + 6*((s+b)*(c)) + 6*((s+a+b)*(c+d)) + 8*((-a)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_pos (by decide) (Int.mul_pos h1 h1))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos (by decide) (Int.mul_pos h3 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h10)))
  · apply passLt paid ⟨0,1,0,0,0⟩ ⟨2,0,0,1,2⟩
    apply strictOf (g:=2) (y:=7*((-b+d)*(-b)) + 2*((-b+d)*(c)) + 6*((-b+d)*(c+d)) + 4*((s+a)*(s-d)) + 7*((s+b)*(-b)) + 5*((s-d)*(-b)) + 4*((-b)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h5))) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h9) h11)))
  · apply passLe paid hs ⟨0,0,2,0,0⟩ ⟨1,1,0,1,1⟩
    apply weakOf (g:=1) (y:=3*((-b+d)*(c+d)) + 3*((s+b)*(c+d)) + 3*((s-d)*(c+d)) + 6*((s-c-d)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))
  · apply passLt paid ⟨1,0,1,0,0⟩ ⟨0,1,0,1,1⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(s+a+b)) + 2*((s+b-c-d)*(s+b)) + 2*((s+b-c-d)*(c+d)) + 4*((s+b)*(c)) + 2*((s-d)*(c)) + 2*((s-c-d)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))
  · apply passLt paid ⟨2,0,1,1,0⟩ ⟨0,2,0,0,4⟩
    apply strictOf (g:=1) (y:=3*((-a+c)*(s+a+b)) + (-a+c)*(c) + 6*((-b+d)*(s+a+b)) + 6*((s+a)*(s+a)) + 2*((s+a)*(s-c-d)) + 4*((s+b-c-d)*(c+d)) + (s+b)*(c) + 2*((s-d)*(s+a+b)) + 3*((s+a+b)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_nonneg (Int.le_of_lt h0) h10)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_pos (by decide) (Int.mul_pos h2 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (Int.le_of_lt h4) h10)) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8)))
  · apply passLt paid ⟨0,0,5,1,0⟩ ⟨7,7,0,0,1⟩
    apply strictOf (g:=1) (y:=8*((-a+c)*(-b+d)) + 4*((-a+c)*(s+a+b)) + 16*((-b+d)*(c+d)) + 8*((s+b-c-d)*(c+d)) + 2*((s+b)*(s+b)) + 8*((s+b)*(c+d)) + 4*((s+a+b)*(s+a+b)) + 4*((s+a+b)*(c)) + 8*((s-c-d)*(c+d)) + 8*((-a)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos (by decide) (Int.mul_pos h6 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11)))

def passT31100 (k : Nat) := (orders k).filter gateT31100
theorem countT31100k10 : (passT31100 10).length=41 := by decide +kernel
theorem countT31100k11 : (passT31100 11).length=77 := by decide +kernel
theorem countT31100k13 : (passT31100 13).length=165 := by decide +kernel
theorem countT31100k17 : (passT31100 17).length=554 := by decide +kernel
#print axioms wallsT31100

end Gate66
