import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT11000 (w : Five) : Bool :=
  Nat.blt (dot ⟨3,0,1,1,2⟩ w) (dot ⟨0,3,0,0,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,1,1⟩ w) (dot ⟨0,1,1,0,0⟩ w) &&
  Nat.blt (dot ⟨2,0,2,0,5⟩ w) (dot ⟨0,4,0,4,0⟩ w) &&
  Nat.blt (dot ⟨0,0,3,1,0⟩ w) (dot ⟨3,3,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,5⟩ w) (dot ⟨7,1,7,7,0⟩ w) &&
  Nat.blt (dot ⟨3,0,1,0,3⟩ w) (dot ⟨0,3,0,1,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,1⟩ w) (dot ⟨1,1,0,1,0⟩ w)

theorem wallsT11000 (h : gets k T1 ⟨true,false,false,false⟩ w) :
    gateT11000 w = true := by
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
  have h9 : 0≤(b) := by omega
  have h10 : 0≤(d) := by omega
  have h11 : 0≤(c+d) := by omega
  simp only [gateT11000,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨3,0,1,1,2⟩ ⟨0,3,0,0,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s-d)) + 2*((-a+c)*(b)) + 8*((-b+d)*(b)) + 4*((s+b-c-d)*(c+d)) + 2*((s+b)*(b)) + 8*((s-d)*(b)) + 2*((s-d)*(c+d)) + 2*((s+a+b)*(d)) + 6*((b)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 h11)))
  · apply passLt paid ⟨1,0,0,1,1⟩ ⟨0,1,1,0,0⟩
    apply strictOf (g:=1) (y:=(-b+d)*(s+b-c-d) + (-b+d)*(b) + 3*((s+b-c-d)*(d)) + 5*((s-d)*(b)) + 3*((b)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos h1 h3) (Int.mul_nonneg (Int.le_of_lt h1) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 h11)))
  · apply passLt paid ⟨2,0,2,0,5⟩ ⟨0,4,0,4,0⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-a+c)) + 9*((-a+c)*(s+b-c-d)) + 3*((-a+c)*(s-c-d)) + 9*((-b+d)*(b)) + 6*((s+a)*(-a)) + 15*((s+a)*(b)) + 3*((s+b)*(b)) + 3*((b)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_pos (by decide) (Int.mul_pos h0 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 h11)))
  · apply passLt paid ⟨0,0,3,1,0⟩ ⟨3,3,0,0,1⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(-b+d)) + 8*((-b+d)*(c+d)) + 6*((s+b-c-d)*(c+d)) + 6*((s+b)*(c+d)) + 4*((s-d)*(s+a+b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6)))
  · apply passLt paid ⟨0,0,0,0,5⟩ ⟨7,1,7,7,0⟩
    apply strictOf (g:=1) (y:=24*((-b+d)*(-a)) + 6*((s+b-c-d)*(s+b-c-d)) + 24*((s-d)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h8)) (Int.mul_pos (by decide) (Int.mul_pos h3 h3))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8)))
  · apply passLt paid ⟨3,0,1,0,3⟩ ⟨0,3,0,1,0⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s-d)) + 9*((-b+d)*(b)) + 4*((s+b-c-d)*(c+d)) + 3*((s+b)*(b)) + 4*((s-d)*(-a)) + 9*((s-d)*(b)) + 8*((b)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 h11)))
  · apply passLt paid ⟨0,0,1,0,1⟩ ⟨1,1,0,1,0⟩
    apply strictOf (g:=1) (y:=(-a+c)*(-b+d) + (-a+c)*(s+b) + (-a+c)*(s-d) + 2*((-a+c)*(s-c-d)) + 4*((s+a)*(b)) + 2*((-a)*(c+d)) + 2*((d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos h0 h1) (Int.mul_pos h0 h4)) (Int.mul_pos h0 h5)) (Int.mul_pos (by decide) (Int.mul_pos h0 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h11)))

def passT11000 (k : Nat) := (orders k).filter gateT11000
theorem countT11000k10 : (passT11000 10).length=9 := by decide +kernel
theorem countT11000k11 : (passT11000 11).length=20 := by decide +kernel
theorem countT11000k13 : (passT11000 13).length=49 := by decide +kernel
theorem countT11000k17 : (passT11000 17).length=194 := by decide +kernel
#print axioms wallsT11000

end Gate66
