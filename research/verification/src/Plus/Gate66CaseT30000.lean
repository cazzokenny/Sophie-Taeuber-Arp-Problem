import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT30000 (w : Five) : Bool :=
  Nat.blt (dot ⟨2,0,1,2,0⟩ w) (dot ⟨0,0,0,0,1⟩ w) &&
  Nat.blt (dot ⟨1,0,0,1,1⟩ w) (dot ⟨0,1,0,0,0⟩ w)

theorem wallsT30000 (h : gets k T3 ⟨false,false,false,false⟩ w) :
    gateT30000 w = true := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := h
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have h0 : 0<(-a+c) := by omega
  have h1 : 0<(-b+d) := by omega
  have h2 : 0<(s+a) := by omega
  have h3 : 0<(s+b-c-d) := by omega
  have h4 : 0<(s+b) := by omega
  have h5 : 0<(s-d) := by omega
  have h7 : 0<(s-c-d) := by omega
  have h8 : 0≤(a) := by omega
  have h9 : 0≤(b) := by omega
  simp only [gateT30000,Bool.and_eq_true]
  refine ⟨?_,?_⟩
  · apply passLt paid ⟨2,0,1,2,0⟩ ⟨0,0,0,0,1⟩
    apply strictOf (g:=1) (y:=3*((-a+c)*(a)) + 2*((-a+c)*(b)) + 2*((-b+d)*(s+b-c-d)) + 5*((-b+d)*(a)) + (s+b)*(a) + 2*((s-d)*(a)) + 3*((s-c-d)*(a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (Int.le_of_lt h4) h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h8)))
  · apply passLt paid ⟨1,0,0,1,1⟩ ⟨0,1,0,0,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(b)) + 2*((-b+d)*(s+b-c-d)) + 2*((-b+d)*(b)) + 2*((s+a)*(b)) + 2*((s+b)*(b)) + 2*((s-d)*(b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9)) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9)))

def passT30000 (k : Nat) := (orders k).filter gateT30000
theorem countT30000k10 : (passT30000 10).length=0 := by decide +kernel
theorem countT30000k11 : (passT30000 11).length=0 := by decide +kernel
theorem countT30000k13 : (passT30000 13).length=0 := by decide +kernel
theorem countT30000k17 : (passT30000 17).length=0 := by decide +kernel
#print axioms wallsT30000

end Gate66
