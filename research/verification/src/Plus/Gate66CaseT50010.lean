import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT50010 (w : Five) : Bool :=
  Nat.blt (dot ⟨5,5,2,0,0⟩ w) (dot ⟨0,0,0,1,4⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,4⟩ w) (dot ⟨0,0,2,5,0⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,0⟩ w) (dot ⟨0,0,0,0,1⟩ w) &&
  Nat.blt (dot ⟨1,0,0,0,0⟩ w) (dot ⟨0,1,1,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,3,0,0⟩ w) (dot ⟨4,4,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,1⟩ w) (dot ⟨0,0,1,1,0⟩ w)

theorem wallsT50010 (h : gets k T5 ⟨false,false,true,false⟩ w) :
    gateT50010 w = true := by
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
  have h9 : 0≤(c) := by omega
  have h10 : 0<(-a-d) := by omega
  have h11 : 0≤(c+d) := by omega
  simp only [gateT50010,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨5,5,2,0,0⟩ ⟨0,0,0,1,4⟩
    apply strictOf (g:=2) (y:=33*((-a+c)*(a)) + 12*((-a+c)*(-a-d)) + 45*((-b+d)*(a)) + 3*((s+a)*(a)) + 21*((s+b-c-d)*(a)) + 24*((s+a+b)*(a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_pos (by decide) (Int.mul_pos h0 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h8)))
  · apply passLt paid ⟨1,1,0,0,4⟩ ⟨0,0,2,5,0⟩
    apply strictOf (g:=2) (y:=12*((-a+c)*(-a-d)) + 9*((-b+d)*(-a-d)) + 30*((s+a)*(-a-d)) + 9*((s+b)*(-a-d)) + 9*((s-d)*(-a-d)) + 6*((a)*(c)) + 6*((a)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h10)) (Int.mul_pos (by decide) (Int.mul_pos h1 h10))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h8 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h8 h11)))
  · apply passLt paid ⟨1,1,0,0,0⟩ ⟨0,0,0,0,1⟩
    apply strictOf (g:=2) (y:=2*((-b+d)*(-b+d)) + 4*((-b+d)*(s+b-c-d)) + 9*((-b+d)*(a)) + 2*((s+a)*(a)) + 2*((s+b-c-d)*(s+b-c-d)) + 9*((s+b)*(a)) + (s-d)*(a))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h1)) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_pos (by decide) (Int.mul_pos h3 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_nonneg (Int.le_of_lt h5) h8))
  · apply passLt paid ⟨1,0,0,0,0⟩ ⟨0,1,1,0,0⟩
    apply strictOf (g:=2) (y:=4*((-a+c)*(s+b)) + 2*((-b+d)*(-b+d)) + 9*((-b+d)*(s+b-c-d)) + 4*((-b+d)*(a)) + 3*((s+b-c-d)*(s+b)) + (s+b-c-d)*(s-d) + 2*((s+b-c-d)*(s-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h4)) (Int.mul_pos (by decide) (Int.mul_pos h1 h1))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos h3 h5)) (Int.mul_pos (by decide) (Int.mul_pos h3 h7)))
  · apply passLt paid ⟨0,0,3,0,0⟩ ⟨4,4,0,0,1⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(-b+d)) + 2*((-a+c)*(s+b)) + 10*((-b+d)*(c+d)) + 4*((s+b-c-d)*(c+d)) + 8*((s+b)*(c+d)) + 2*((s+a+b)*(-a-d)) + 6*((s-c-d)*(c+d)) + 3*((a)*(a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos (by decide) (Int.mul_pos h6 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h8 h8)))
  · apply passLt paid ⟨0,0,0,0,1⟩ ⟨0,0,1,1,0⟩
    apply strictOf (g:=1) (y:=(-b+d)*(-b+d) + 2*((-b+d)*(s+b-c-d)) + 2*((-b+d)*(-a-d)) + 2*((s+a)*(-a-d)) + (s+b-c-d)*(s+b-c-d) + 2*((s+b)*(-a-d)) + 2*((s-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos h1 h1) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h1 h10))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos h3 h3)) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10)))

def passT50010 (k : Nat) := (orders k).filter gateT50010
theorem countT50010k10 : (passT50010 10).length=2 := by decide +kernel
theorem countT50010k11 : (passT50010 11).length=4 := by decide +kernel
theorem countT50010k13 : (passT50010 13).length=11 := by decide +kernel
theorem countT50010k17 : (passT50010 17).length=44 := by decide +kernel
#print axioms wallsT50010

end Gate66
