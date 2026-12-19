import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT31000 (w : Five) : Bool :=
  Nat.blt (dot ⟨1,0,0,1,1⟩ w) (dot ⟨0,1,0,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨0,0,0,1,1⟩ w)

theorem wallsT31000 (h : gets k T3 ⟨true,false,false,false⟩ w) :
    gateT31000 w = true := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := h
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have h1 : 0<(-b+d) := by omega
  have h2 : 0<(s+a) := by omega
  have h3 : 0<(s+b-c-d) := by omega
  have h4 : 0<(s+b) := by omega
  have h5 : 0<(s-d) := by omega
  have h7 : 0<(s-c-d) := by omega
  have h9 : 0≤(b) := by omega
  have h10 : 0≤(c) := by omega
  have h11 : 0≤(c+d) := by omega
  simp only [gateT31000,Bool.and_eq_true]
  refine ⟨?_,?_⟩
  · apply passLt paid ⟨1,0,0,1,1⟩ ⟨0,1,0,0,0⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(s+b-c-d)) + 2*((-b+d)*(b)) + 2*((s+b)*(b)) + 4*((s-d)*(b)) + 2*((b)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h3)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 h11)))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨0,0,0,1,1⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(s+a)) + (-b+d)*(c) + (s+b)*(c) + 2*((s-d)*(c)) + 3*((s-c-d)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h2)) (Int.mul_nonneg (Int.le_of_lt h1) h10)) (Int.mul_nonneg (Int.le_of_lt h4) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))

def passT31000 (k : Nat) := (orders k).filter gateT31000
theorem countT31000k10 : (passT31000 10).length=4 := by decide +kernel
theorem countT31000k11 : (passT31000 11).length=6 := by decide +kernel
theorem countT31000k13 : (passT31000 13).length=17 := by decide +kernel
theorem countT31000k17 : (passT31000 17).length=79 := by decide +kernel
#print axioms wallsT31000

end Gate66
