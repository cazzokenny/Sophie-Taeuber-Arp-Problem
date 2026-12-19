import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP21001 (w : Five) : Bool :=
  Nat.blt (dot ⟨0,0,0,0,1⟩ w) (dot ⟨0,0,0,1,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨1,1,1,0,0⟩ w) &&
  Nat.blt (dot ⟨2,0,0,0,0⟩ w) (dot ⟨0,1,1,1,1⟩ w) &&
  Nat.blt (dot ⟨0,3,1,0,0⟩ w) (dot ⟨3,0,0,3,3⟩ w) &&
  Nat.blt (dot ⟨0,0,5,0,0⟩ w) (dot ⟨7,7,0,1,7⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,1⟩ w) (dot ⟨0,0,2,2,0⟩ w) &&
  Nat.blt (dot ⟨0,5,0,0,0⟩ w) (dot ⟨1,0,1,7,1⟩ w) &&
  Nat.blt (dot ⟨3,0,0,0,0⟩ w) (dot ⟨0,6,0,2,1⟩ w) &&
  Nat.blt (dot ⟨8,5,0,0,0⟩ w) (dot ⟨0,0,19,7,1⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨2,2,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,2,0,0,0⟩ w) (dot ⟨1,0,0,2,2⟩ w) &&
  Nat.blt (dot ⟨0,5,0,0,11⟩ w) (dot ⟨7,0,1,13,0⟩ w) &&
  Nat.blt (dot ⟨0,0,2,0,0⟩ w) (dot ⟨1,4,0,1,4⟩ w) &&
  Nat.blt (dot ⟨0,7,1,0,1⟩ w) (dot ⟨5,0,0,11,0⟩ w)

theorem wallsP21001 (h : gets k P2 ⟨true,false,false,true⟩ w) :
    gateP21001 w = true := by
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
  have h9 : 0≤(c) := by omega
  have h10 : 0≤(d) := by omega
  have h11 : 0<(-a-d) := by omega
  simp only [gateP21001,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨0,0,0,0,1⟩ ⟨0,0,0,1,0⟩
    apply strictOf (g:=1) (y:=(-b+d)*(-a-d) + 3*((s+a)*(-a-d)) + (s+b)*(-a-d) + 2*((s-d)*(-a-d)) + (s+a+b)*(s+a+b))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos h1 h11) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos h4 h11)) (Int.mul_pos (by decide) (Int.mul_pos h5 h11))) (Int.mul_pos h6 h6))
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨1,1,1,0,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(d)) + (-b+d)*(d) + 2*((s-c)*(d)) + (s+b)*(d) + 3*((s-d)*(d)) + (s+a+b)*(s+a+b))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10)) (Int.mul_nonneg (Int.le_of_lt h1) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h10))) (Int.mul_nonneg (Int.le_of_lt h4) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_pos h6 h6))
  · apply passLt paid ⟨2,0,0,0,0⟩ ⟨0,1,1,1,1⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(s+a+b)) + 6*((-b+d)*(s-c-d)) + 6*((s+a+b)*(s-c-d)) + 6*((-a-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_pos (by decide) (Int.mul_pos h6 h7))) (Int.mul_pos (by decide) (Int.mul_pos h11 h11)))
  · apply passLt paid ⟨0,3,1,0,0⟩ ⟨3,0,0,3,3⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-b)) + 4*((-b+d)*(c)) + 6*((s+a)*(-b)) + 6*((s+b)*(-b)) + 4*((s-d)*(s-c-d)) + 2*((-b)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_pos (by decide) (Int.mul_pos h5 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h9)))
  · apply passLt paid ⟨0,0,5,0,0⟩ ⟨7,7,0,1,7⟩
    apply strictOf (g:=1) (y:=24*((-b+d)*(c)) + 6*((s+a)*(s+a)) + 24*((s+b)*(c)) + 6*((d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9)) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h10)))
  · apply passLt paid ⟨1,1,0,0,1⟩ ⟨0,0,2,2,0⟩
    apply strictOf (g:=2) (y:=9*((-a+c)*(s-c-d)) + 3*((s+a)*(s-c-d)) + 6*((s+a)*(-a-d)) + 6*((s-c)*(s-c)) + 3*((s-c)*(s-c-d)) + 6*((c)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h7)) (Int.mul_pos (by decide) (Int.mul_pos h2 h7))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos (by decide) (Int.mul_pos h3 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 (Int.le_of_lt h11))))
  · apply passLt paid ⟨0,5,0,0,0⟩ ⟨1,0,1,7,1⟩
    apply strictOf (g:=1) (y:=3*((-a+c)*(s-c-d)) + 6*((-a+c)*(-b)) + 6*((s+a)*(-b)) + 6*((s+a)*(-a-d)) + 3*((s-c)*(s-c-d)) + 6*((s+b)*(s-c-d)) + 6*((s+b)*(-b)) + 3*((s-d)*(s-c-d)) + 6*((s-d)*(-b)) + 3*((s-d)*(-a-d)) + 3*((c)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h7)) (Int.mul_pos (by decide) (Int.mul_pos h0 h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos (by decide) (Int.mul_pos h3 h7))) (Int.mul_pos (by decide) (Int.mul_pos h4 h7))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_pos (by decide) (Int.mul_pos h5 h7))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8))) (Int.mul_pos (by decide) (Int.mul_pos h5 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 (Int.le_of_lt h11))))
  · apply passLt paid ⟨3,0,0,0,0⟩ ⟨0,6,0,2,1⟩
    apply strictOf (g:=3) (y:=29*((-a+c)*(s+a+b)) + 18*((-a+c)*(-a-d)) + 5*((-b+d)*(s+a+b)) + 2*((s+a)*(s+a+b)) + 11*((s+a)*(s-c-d)) + 20*((s+b)*(s+a+b)) + 18*((s+b)*(c)) + 12*((s+b)*(-a-d)) + 7*((s-c-d)*(-b)) + 6*((-a-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_pos (by decide) (Int.mul_pos h0 h11))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h7))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h7 h8))) (Int.mul_pos (by decide) (Int.mul_pos h11 h11)))
  · apply passLt paid ⟨8,5,0,0,0⟩ ⟨0,0,19,7,1⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(s-c-d)) + 6*((-b+d)*(s+a+b)) + 6*((-b+d)*(s-c-d)) + 12*((s+a)*(s-c)) + 36*((s-c)*(s-c)) + 12*((s+a+b)*(-a-d)) + 24*((s-c-d)*(c)) + 12*((s-c-d)*(d)) + 6*((-a-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h7)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_pos (by decide) (Int.mul_pos h2 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h3))) (Int.mul_pos (by decide) (Int.mul_pos h6 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10))) (Int.mul_pos (by decide) (Int.mul_pos h11 h11)))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨2,2,0,0,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(d)) + 5*((-b+d)*(c)) + 5*((s+b)*(c)) + (s-d)*(c) + (s+a+b)*(s+a+b) + (d)*(d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (Int.le_of_lt h5) h9)) (Int.mul_pos h6 h6)) (Int.mul_nonneg h10 h10))
  · apply passLt paid ⟨0,2,0,0,0⟩ ⟨1,0,0,2,2⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-b)) + 2*((-b+d)*(s+a)) + 2*((s+a)*(-b)) + 2*((s+b)*(s-c-d)) + 4*((s+b)*(-b)) + 2*((s-d)*(s-c-d)) + 2*((s-d)*(-b)) + 2*((-b)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h2))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h7))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_pos (by decide) (Int.mul_pos h5 h7))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h9)))
  · apply passLt paid ⟨0,5,0,0,11⟩ ⟨7,0,1,13,0⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(-b)) + 6*((-b+d)*(-b+d)) + 24*((-b+d)*(-a-d)) + 24*((s+a)*(-a-d)) + 12*((s-c)*(-a-d)) + 24*((s-d)*(-a-d)) + 12*((s+a+b)*(s-c-d)) + 6*((d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h1))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos (by decide) (Int.mul_pos h3 h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h11))) (Int.mul_pos (by decide) (Int.mul_pos h6 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h10)))
  · apply passLt paid ⟨0,0,2,0,0⟩ ⟨1,4,0,1,4⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(s+a+b)) + 6*((-a+c)*(c)) + 6*((s+a)*(s+a)) + 6*((s-c)*(c)) + 6*((c)*(d)) + 3*((-a-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9))) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 h10))) (Int.mul_pos (by decide) (Int.mul_pos h11 h11)))
  · apply passLt paid ⟨0,7,1,0,1⟩ ⟨5,0,0,11,0⟩
    apply strictOf (g:=1) (y:=24*((-a+c)*(-b)) + 3*((-b+d)*(-a-d)) + 12*((s+a)*(-a-d)) + 9*((s+b)*(-a-d)) + 12*((s-d)*(s-c-d)) + 6*((s-d)*(-b)) + 3*((s-d)*(-a-d)) + 6*((s+a+b)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h7))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8))) (Int.mul_pos (by decide) (Int.mul_pos h5 h11))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8)))

def passP21001 (k : Nat) := (orders k).filter gateP21001
theorem countP21001k10 : (passP21001 10).length=27 := by decide +kernel
theorem countP21001k11 : (passP21001 11).length=41 := by decide +kernel
theorem countP21001k13 : (passP21001 13).length=96 := by decide +kernel
theorem countP21001k17 : (passP21001 17).length=321 := by decide +kernel
#print axioms wallsP21001

end Gate66
