import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT30100 (w : Five) : Bool :=
  Nat.blt (dot ⟨1,0,1,1,0⟩ w) (dot ⟨0,0,0,0,1⟩ w) &&
  Nat.blt (dot ⟨2,0,0,0,0⟩ w) (dot ⟨0,1,1,1,0⟩ w) &&
  Nat.blt (dot ⟨3,1,2,3,0⟩ w) (dot ⟨0,0,0,0,3⟩ w) &&
  Nat.blt (dot ⟨1,0,0,0,0⟩ w) (dot ⟨0,1,1,0,0⟩ w) &&
  Nat.blt (dot ⟨5,0,0,0,0⟩ w) (dot ⟨0,1,1,1,1⟩ w) &&
  Nat.blt (dot ⟨0,0,2,1,0⟩ w) (dot ⟨1,1,0,0,1⟩ w)

theorem wallsT30100 (h : gets k T3 ⟨false,true,false,false⟩ w) :
    gateT30100 w = true := by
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
  have h8 : 0≤(a) := by omega
  have h9 : 0<(-b) := by omega
  have h10 : 0≤(c) := by omega
  have h11 : 0≤(c+d) := by omega
  simp only [gateT30100,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨1,0,1,1,0⟩ ⟨0,0,0,0,1⟩
    apply strictOf (g:=2) (y:=4*((-a+c)*(a)) + 5*((-b+d)*(a)) + 2*((s+b-c-d)*(c+d)) + (s+b)*(a) + (s-d)*(a) + 4*((s+a+b)*(-b)) + 2*((s+a+b)*(c+d)) + 6*((s-c-d)*(a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (Int.le_of_lt h4) h8)) (Int.mul_nonneg (Int.le_of_lt h5) h8)) (Int.mul_pos (by decide) (Int.mul_pos h6 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h8)))
  · apply passLt paid ⟨2,0,0,0,0⟩ ⟨0,1,1,1,0⟩
    apply strictOf (g:=2) (y:=2*((-a+c)*(-a+c)) + 6*((-a+c)*(s+b-c-d)) + 4*((-a+c)*(c)) + 9*((-b+d)*(s+b-c-d)) + 4*((-b+d)*(a)) + 3*((s+b-c-d)*(s+b)) + 3*((s+b-c-d)*(s-d)) + 2*((s+b)*(s+a+b)) + 2*((a)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos (by decide) (Int.mul_pos h3 h5))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h8 h11)))
  · apply passLt paid ⟨3,1,2,3,0⟩ ⟨0,0,0,0,3⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(a)) + 2*((-b+d)*(s-c-d)) + 10*((-b+d)*(a)) + 2*((s+b-c-d)*(-b)) + 2*((s+b)*(a)) + 4*((s-d)*(a)) + 4*((s+a+b)*(-b)) + 6*((s-c-d)*(a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_pos (by decide) (Int.mul_pos h3 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8))) (Int.mul_pos (by decide) (Int.mul_pos h6 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h8)))
  · apply passLt paid ⟨1,0,0,0,0⟩ ⟨0,1,1,0,0⟩
    apply strictOf (g:=2) (y:=2*((-a+c)*(s+b)) + 2*((-b+d)*(-b+d)) + 9*((-b+d)*(s+b-c-d)) + 4*((-b+d)*(a)) + 3*((s+b-c-d)*(s+b)) + (s+b-c-d)*(s-d) + 2*((s+b-c-d)*(s-c-d)) + 2*((s+b)*(s+a+b)) + 2*((s+b)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h4)) (Int.mul_pos (by decide) (Int.mul_pos h1 h1))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos h3 h5)) (Int.mul_pos (by decide) (Int.mul_pos h3 h7))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10)))
  · apply passLt paid ⟨5,0,0,0,0⟩ ⟨0,1,1,1,1⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(s+b-c-d)) + 6*((-b+d)*(s+b-c-d)) + 12*((-b+d)*(a)) + 6*((s+a)*(s+b-c-d)) + 6*((c)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h10)))
  · apply passLt paid ⟨0,0,2,1,0⟩ ⟨1,1,0,0,1⟩
    apply strictOf (g:=2) (y:=(-a+c)*(-b+d) + (-a+c)*(s+a+b) + 3*((-a+c)*(a)) + 3*((-b+d)*(c)) + 5*((-b+d)*(c+d)) + 2*((s+a)*(c+d)) + 3*((s+b-c-d)*(c)) + 5*((s+b)*(c+d)) + 3*((s-d)*(a)) + 6*((s-c-d)*(a)) + 5*((s-c-d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos h0 h1) (Int.mul_pos h0 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h11)))

def passT30100 (k : Nat) := (orders k).filter gateT30100
theorem countT30100k10 : (passT30100 10).length=5 := by decide +kernel
theorem countT30100k11 : (passT30100 11).length=7 := by decide +kernel
theorem countT30100k13 : (passT30100 13).length=21 := by decide +kernel
theorem countT30100k17 : (passT30100 17).length=88 := by decide +kernel
#print axioms wallsT30100

end Gate66
