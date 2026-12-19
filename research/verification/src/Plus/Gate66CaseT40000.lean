import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT40000 (w : Five) : Bool :=
  Nat.blt (dot ⟨1,0,0,1,1⟩ w) (dot ⟨0,1,0,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨0,0,0,1,1⟩ w) &&
  Nat.blt (dot ⟨1,0,1,3,0⟩ w) (dot ⟨0,1,0,0,3⟩ w) &&
  Nat.blt (dot ⟨1,0,1,0,1⟩ w) (dot ⟨0,1,0,1,0⟩ w)

theorem wallsT40000 (h : gets k T4 ⟨false,false,false,false⟩ w) :
    gateT40000 w = true := by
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
  have h8 : 0≤(b) := by omega
  have h9 : 0≤(c) := by omega
  have h10 : 0≤(a+d) := by omega
  simp only [gateT40000,Bool.and_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨1,0,0,1,1⟩ ⟨0,1,0,0,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(b)) + 2*((-b+d)*(s+b-c-d)) + 2*((-b+d)*(b)) + 2*((s+a)*(b)) + 2*((s+b)*(b)) + 2*((s-d)*(b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8)))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨0,0,0,1,1⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(s+a)) + (-b+d)*(c) + (s+b)*(c) + 2*((s-d)*(c)) + 3*((s-c-d)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h2)) (Int.mul_nonneg (Int.le_of_lt h1) h9)) (Int.mul_nonneg (Int.le_of_lt h4) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9)))
  · apply passLt paid ⟨1,0,1,3,0⟩ ⟨0,1,0,0,3⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(b)) + 4*((-b+d)*(s+a+b)) + 2*((-b+d)*(a+d)) + 2*((s+b)*(a+d)) + 10*((s-d)*(a+d)) + 2*((b)*(b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h8 h8)))
  · apply passLt paid ⟨1,0,1,0,1⟩ ⟨0,1,0,1,0⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s-d)) + 5*((-b+d)*(b)) + 4*((s+b-c-d)*(c)) + 3*((s+b)*(b)) + (s-d)*(b))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_nonneg (Int.le_of_lt h5) h8))

def passT40000 (k : Nat) := (orders k).filter gateT40000
theorem countT40000k10 : (passT40000 10).length=3 := by decide +kernel
theorem countT40000k11 : (passT40000 11).length=5 := by decide +kernel
theorem countT40000k13 : (passT40000 13).length=14 := by decide +kernel
theorem countT40000k17 : (passT40000 17).length=62 := by decide +kernel
#print axioms wallsT40000

end Gate66
