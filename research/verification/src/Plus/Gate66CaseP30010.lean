import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP30010 (w : Five) : Bool :=
  Nat.blt (dot ⟨1,0,0,0,2⟩ w) (dot ⟨0,1,0,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,1⟩ w) (dot ⟨0,0,0,1,0⟩ w) &&
  Nat.blt (dot ⟨8,0,0,5,5⟩ w) (dot ⟨0,7,1,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨0,1,0,0,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,1,1⟩ w) (dot ⟨0,1,1,0,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,0,1⟩ w) (dot ⟨0,0,1,2,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,4⟩ w) (dot ⟨2,0,1,2,0⟩ w)

theorem wallsP30010 (h : gets k P3 ⟨false,false,true,false⟩ w) :
    gateP30010 w = true := by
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
  have h9 : 0≤(d) := by omega
  have h10 : 0<(-a-d) := by omega
  have h11 : 0≤(b+c) := by omega
  simp only [gateP30010,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨1,0,0,0,2⟩ ⟨0,1,0,0,0⟩
    apply strictOf (g:=6) (y:=13*((-a+c)*(b)) + 5*((-a+c)*(-a-d)) + 14*((-b+d)*(b)) + 27*((s+a)*(b)) + 17*((s+a)*(-a-d)) + 9*((s+b)*(b)) + 7*((s+b)*(-a-d)) + (s-d)*(b+c) + 5*((s+a+b)*(b+c)) + 6*((s-c-d)*(b+c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_pos (by decide) (Int.mul_pos h0 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_nonneg (Int.le_of_lt h5) h11)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h11)))
  · apply passLt paid ⟨0,0,0,0,1⟩ ⟨0,0,0,1,0⟩
    apply strictOf (g:=1) (y:=(-b+d)*(-a-d) + 2*((s+a)*(b)) + 2*((s+a)*(-a-d)) + (s+b)*(-a-d) + (s-d)*(s-d) + (s-d)*(-a-d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos h1 h10) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos h4 h10)) (Int.mul_pos h5 h5)) (Int.mul_pos h5 h10))
  · apply passLt paid ⟨8,0,0,5,5⟩ ⟨0,7,1,0,0⟩
    apply strictOf (g:=1) (y:=24*((-a+c)*(b)) + 6*((-b+d)*(s+a+b)) + 6*((-b+d)*(s-c-d)) + 24*((s+a)*(b)) + 6*((s-c)*(b)) + 6*((s+b)*(b)) + 6*((s-d)*(b+c)) + 6*((s-c-d)*(b+c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h11)))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨0,1,0,0,0⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(b+c)) + 2*((s-c)*(b+c)) + 2*((s+b)*(b+c)) + (s-d)*(s+a+b) + (s-d)*(b) + (s-d)*(-a-d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos h5 h6)) (Int.mul_nonneg (Int.le_of_lt h5) h8)) (Int.mul_pos h5 h10))
  · apply passLt paid ⟨1,0,0,1,1⟩ ⟨0,1,1,0,0⟩
    apply strictOf (g:=1) (y:=3*((-a+c)*(b)) + 2*((-b+d)*(-b+d)) + 4*((-b+d)*(s-c-d)) + 2*((-b+d)*(b)) + 3*((s+a)*(b)) + 3*((s-c)*(b)) + 2*((s-d)*(b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h1))) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8)))
  · apply passLt paid ⟨1,0,0,0,1⟩ ⟨0,0,1,2,0⟩
    apply strictOf (g:=2) (y:=(-a+c)*(s-c-d) + 8*((-b+d)*(s-c-d)) + 2*((s+a)*(b)) + 5*((s+a)*(-a-d)) + 3*((s-c)*(s-c-d)) + 5*((s-d)*(s+a+b)) + 10*((s-d)*(-a-d)) + (s-d)*(b+c) + (s+a+b)*(-a-d) + (-a-d)*(b+c))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos h0 h7) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h3 h7))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10))) (Int.mul_nonneg (Int.le_of_lt h5) h11)) (Int.mul_pos h6 h10)) (Int.mul_nonneg (Int.le_of_lt h10) h11))
  · apply passLt paid ⟨0,0,0,0,4⟩ ⟨2,0,1,2,0⟩
    apply strictOf (g:=1) (y:=6*((-b+d)*(d)) + 10*((-b+d)*(-a-d)) + 4*((s+a)*(b)) + 6*((s+a)*(-a-d)) + 2*((s+b)*(-a-d)) + 4*((s-d)*(-a-d)) + (s-c-d)*(s-c-d) + 2*((s-c-d)*(b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9)) (Int.mul_pos (by decide) (Int.mul_pos h1 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10))) (Int.mul_pos h7 h7)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h8)))

def passP30010 (k : Nat) := (orders k).filter gateP30010
theorem countP30010k10 : (passP30010 10).length=2 := by decide +kernel
theorem countP30010k11 : (passP30010 11).length=6 := by decide +kernel
theorem countP30010k13 : (passP30010 13).length=16 := by decide +kernel
theorem countP30010k17 : (passP30010 17).length=71 := by decide +kernel
#print axioms wallsP30010

end Gate66
