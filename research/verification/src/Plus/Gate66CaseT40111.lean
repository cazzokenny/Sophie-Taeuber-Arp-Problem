import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT40111 (w : Five) : Bool :=
  Nat.blt (dot ⟨2,0,0,1,1⟩ w) (dot ⟨0,1,0,0,0⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,0⟩ w) (dot ⟨0,0,1,0,0⟩ w)

theorem wallsT40111 (h : gets k T4 ⟨false,true,true,true⟩ w) :
    gateT40111 w = true := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := h
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have h0 : 0<(-a+c) := by omega
  have h1 : 0<(-b+d) := by omega
  have h2 : 0<(s+a) := by omega
  have h4 : 0<(s+b) := by omega
  have h5 : 0<(s-d) := by omega
  have h6 : 0<(s+a+b) := by omega
  have h8 : 0≤(b) := by omega
  have h11 : 0<(-c-d) := by omega
  simp only [gateT40111,Bool.and_eq_true]
  refine ⟨?_,?_⟩
  · apply passLt paid ⟨2,0,0,1,1⟩ ⟨0,1,0,0,0⟩
    apply strictOf (g:=2) (y:=8*((-a+c)*(b)) + 4*((-b+d)*(s+a+b)) + 5*((-b+d)*(b)) + 4*((-b+d)*(-c-d)) + 8*((s+a)*(b)) + 3*((s+b)*(b)) + (s-d)*(b))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_nonneg (Int.le_of_lt h5) h8))
  · apply passLt paid ⟨1,1,0,0,0⟩ ⟨0,0,1,0,0⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(s+a)) + 4*((-b+d)*(-c-d)) + 4*((s+b)*(-c-d)) + 2*((s-d)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h2)) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h11)))

def passT40111 (k : Nat) := (orders k).filter gateT40111
theorem countT40111k10 : (passT40111 10).length=0 := by decide +kernel
theorem countT40111k11 : (passT40111 11).length=0 := by decide +kernel
theorem countT40111k13 : (passT40111 13).length=0 := by decide +kernel
theorem countT40111k17 : (passT40111 17).length=2 := by decide +kernel
#print axioms wallsT40111

end Gate66
