import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT30101 (w : Five) : Bool :=
  Nat.blt (dot ⟨1,0,1,1,0⟩ w) (dot ⟨0,0,0,0,1⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,0⟩ w) (dot ⟨0,0,1,0,0⟩ w) &&
  Nat.blt (dot ⟨2,1,0,0,0⟩ w) (dot ⟨0,0,1,1,0⟩ w)

theorem wallsT30101 (h : gets k T3 ⟨false,true,false,true⟩ w) :
    gateT30101 w = true := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := h
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have h0 : 0<(-a+c) := by omega
  have h1 : 0<(-b+d) := by omega
  have h3 : 0<(s+b-c-d) := by omega
  have h4 : 0<(s+b) := by omega
  have h5 : 0<(s-d) := by omega
  have h6 : 0<(s+a+b) := by omega
  have h7 : 0<(s-c-d) := by omega
  have h8 : 0≤(a) := by omega
  have h10 : 0≤(c) := by omega
  have h11 : 0<(-c-d) := by omega
  simp only [gateT30101,Bool.and_eq_true]
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply passLt paid ⟨1,0,1,1,0⟩ ⟨0,0,0,0,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(a)) + 2*((-b+d)*(s+a+b)) + 2*((-b+d)*(a)) + 2*((s+b)*(c)) + 2*((s-d)*(a)) + 2*((s-c-d)*(a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h8)))
  · apply passLt paid ⟨1,1,0,0,0⟩ ⟨0,0,1,0,0⟩
    apply strictOf (g:=2) (y:=2*((-b+d)*(-b+d)) + 4*((-b+d)*(s+b-c-d)) + 4*((-b+d)*(a)) + 5*((-b+d)*(-c-d)) + 9*((s+b)*(-c-d)) + (s-d)*(-c-d) + 2*((s-c-d)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h1)) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos h5 h11)) (Int.mul_pos (by decide) (Int.mul_pos h7 h11)))
  · apply passLt paid ⟨2,1,0,0,0⟩ ⟨0,0,1,1,0⟩
    apply strictOf (g:=2) (y:=2*((-a+c)*(-a+c)) + 4*((-a+c)*(s+b-c-d)) + 4*((-a+c)*(c)) + 4*((-a+c)*(-c-d)) + 4*((-b+d)*(s+b-c-d)) + 4*((-b+d)*(a)) + 5*((-b+d)*(-c-d)) + 9*((s+b)*(-c-d)) + (s-d)*(-c-d) + 2*((s-c-d)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10))) (Int.mul_pos (by decide) (Int.mul_pos h0 h11))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos h5 h11)) (Int.mul_pos (by decide) (Int.mul_pos h7 h11)))

def passT30101 (k : Nat) := (orders k).filter gateT30101
theorem countT30101k10 : (passT30101 10).length=0 := by decide +kernel
theorem countT30101k11 : (passT30101 11).length=0 := by decide +kernel
theorem countT30101k13 : (passT30101 13).length=1 := by decide +kernel
theorem countT30101k17 : (passT30101 17).length=9 := by decide +kernel
#print axioms wallsT30101

end Gate66
