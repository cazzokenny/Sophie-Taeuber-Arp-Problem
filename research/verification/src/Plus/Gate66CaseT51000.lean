import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT51000 (w : Five) : Bool :=
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨0,0,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,3,0,0⟩ w) (dot ⟨0,0,0,4,1⟩ w) &&
  Nat.blt (dot ⟨5,0,0,0,2⟩ w) (dot ⟨0,7,4,1,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,1,4⟩ w) (dot ⟨5,5,2,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,2,5,0⟩ w) (dot ⟨1,1,0,0,4⟩ w) &&
  Nat.blt (dot ⟨3,0,0,0,1⟩ w) (dot ⟨0,3,3,1,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,1⟩ w) (dot ⟨1,1,1,0,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,0,0⟩ w) (dot ⟨0,1,0,1,0⟩ w)

theorem wallsT51000 (h : gets k T5 ⟨true,false,false,false⟩ w) :
    gateT51000 w = true := by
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
  have h9 : 0≤(c) := by omega
  have h10 : 0≤(a+d) := by omega
  have h11 : 0≤(c+d) := by omega
  simp only [gateT51000,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩
    apply strictOf (g:=1) (y:=(-b+d)*(a+d) + (s+a)*(a+d) + (s+b)*(a+d) + 4*((s-d)*(a+d)) + (s-c-d)*(s-c-d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt h1) h10) (Int.mul_nonneg (Int.le_of_lt h2) h10)) (Int.mul_nonneg (Int.le_of_lt h4) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_pos h7 h7))
  · apply passLt paid ⟨0,0,3,0,0⟩ ⟨0,0,0,4,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+a)) + 2*((-a+c)*(s-d)) + 2*((-b+d)*(c)) + 2*((s+b)*(c)) + 4*((s-d)*(c)) + 10*((s-c-d)*(c)) + 2*((-a)*(c)) + 3*((a+d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h2)) (Int.mul_pos (by decide) (Int.mul_pos h0 h5))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h10)))
  · apply passLt paid ⟨5,0,0,0,2⟩ ⟨0,7,4,1,0⟩
    apply strictOf (g:=2) (y:=6*((-a+c)*(-a+c)) + 24*((-a+c)*(s+b-c-d)) + 12*((-a+c)*(c)) + 33*((-b+d)*(s+b-c-d)) + 3*((s+b-c-d)*(s+b)) + 9*((s+b-c-d)*(s-d)) + 6*((s+b-c-d)*(s-c-d)) + 6*((s+b)*(s+b)) + 24*((s+a+b)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos (by decide) (Int.mul_pos h3 h5))) (Int.mul_pos (by decide) (Int.mul_pos h3 h7))) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8)))
  · apply passLt paid ⟨0,0,0,1,4⟩ ⟨5,5,2,0,0⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-a)) + 3*((-a+c)*(a+d)) + 12*((-b+d)*(-a)) + 12*((s+a)*(-a)) + 12*((s+b)*(-a)) + 3*((a+d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h11)))
  · apply passLt paid ⟨0,0,2,5,0⟩ ⟨1,1,0,0,4⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(a+d)) + 6*((-b+d)*(a+d)) + 3*((s+a)*(a+d)) + 6*((s+b)*(a+d)) + 15*((s-d)*(a+d)) + 6*((-a)*(-a)) + 6*((-a)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_pos (by decide) (Int.mul_pos h8 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h9)))
  · apply passLt paid ⟨3,0,0,0,1⟩ ⟨0,3,3,1,0⟩
    apply strictOf (g:=1) (y:=8*((-a+c)*(s+b-c-d)) + 6*((-a+c)*(c)) + 9*((-b+d)*(s+b-c-d)) + 3*((s+b-c-d)*(s+b)) + (s+b-c-d)*(s-d) + 2*((s+b-c-d)*(s-c-d)) + 4*((s+a+b)*(-a)) + 2*((s-c-d)*(s-c-d)) + 2*((-a)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos h3 h5)) (Int.mul_pos (by decide) (Int.mul_pos h3 h7))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_pos (by decide) (Int.mul_pos h7 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h9)))
  · apply passLt paid ⟨0,0,0,0,1⟩ ⟨1,1,1,0,0⟩
    apply strictOf (g:=1) (y:=3*((-b+d)*(-a)) + 2*((s+a)*(-a)) + 3*((s+b)*(-a)) + (s-d)*(-a) + (s-c-d)*(s-c-d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h8)) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_pos h5 h8)) (Int.mul_pos h7 h7))
  · apply passLt paid ⟨1,0,0,0,0⟩ ⟨0,1,0,1,0⟩
    apply strictOf (g:=5) (y:=14*((-a+c)*(s+b-c-d)) + 4*((-a+c)*(c)) + 14*((-b+d)*(s+b-c-d)) + 6*((-b+d)*(c)) + 2*((s+b-c-d)*(s+b)) + 6*((s+b-c-d)*(s-d)) + 2*((s+b)*(s+a+b)) + 14*((s-d)*(c)) + 8*((s+a+b)*(-a)) + 10*((-a)*(c)) + 3*((a+d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos (by decide) (Int.mul_pos h3 h5))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h10)))

def passT51000 (k : Nat) := (orders k).filter gateT51000
theorem countT51000k10 : (passT51000 10).length=13 := by decide +kernel
theorem countT51000k11 : (passT51000 11).length=19 := by decide +kernel
theorem countT51000k13 : (passT51000 13).length=46 := by decide +kernel
theorem countT51000k17 : (passT51000 17).length=167 := by decide +kernel
#print axioms wallsT51000

end Gate66
