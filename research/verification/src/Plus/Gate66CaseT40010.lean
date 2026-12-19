import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT40010 (w : Five) : Bool :=
  Nat.blt (dot ⟨1,0,0,1,1⟩ w) (dot ⟨0,1,0,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,1⟩ w) (dot ⟨0,0,0,1,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨0,0,0,1,1⟩ w)

theorem wallsT40010 (h : gets k T4 ⟨false,false,true,false⟩ w) :
    gateT40010 w = true := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := h
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have h1 : 0<(-b+d) := by omega
  have h2 : 0<(s+a) := by omega
  have h3 : 0<(s+b-c-d) := by omega
  have h4 : 0<(s+b) := by omega
  have h5 : 0<(s-d) := by omega
  have h7 : 0<(s-c-d) := by omega
  have h8 : 0≤(b) := by omega
  have h9 : 0≤(c) := by omega
  have h10 : 0<(-a-d) := by omega
  have h11 : 0≤(c+d) := by omega
  simp only [gateT40010,Bool.and_eq_true]
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply passLt paid ⟨1,0,0,1,1⟩ ⟨0,1,0,0,0⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(s+b-c-d)) + 2*((-b+d)*(b)) + 2*((s+b)*(b)) + 4*((s-d)*(b)) + 2*((b)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h3)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h8 h11)))
  · apply passLt paid ⟨0,0,0,0,1⟩ ⟨0,0,0,1,0⟩
    apply strictOf (g:=1) (y:=(-b+d)*(-a-d) + 2*((s+a)*(b)) + 2*((s+a)*(-a-d)) + (s+b)*(-a-d) + (s-d)*(c) + (s-d)*(-a-d) + (s-c-d)*(c))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos h1 h10) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos h4 h10)) (Int.mul_nonneg (Int.le_of_lt h5) h9)) (Int.mul_pos h5 h10)) (Int.mul_nonneg (Int.le_of_lt h7) h9))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨0,0,0,1,1⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(s+a)) + (-b+d)*(c) + (s+b)*(c) + 2*((s-d)*(c)) + 3*((s-c-d)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h2)) (Int.mul_nonneg (Int.le_of_lt h1) h9)) (Int.mul_nonneg (Int.le_of_lt h4) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9)))

def passT40010 (k : Nat) := (orders k).filter gateT40010
theorem countT40010k10 : (passT40010 10).length=1 := by decide +kernel
theorem countT40010k11 : (passT40010 11).length=2 := by decide +kernel
theorem countT40010k13 : (passT40010 13).length=6 := by decide +kernel
theorem countT40010k17 : (passT40010 17).length=32 := by decide +kernel
#print axioms wallsT40010

end Gate66
