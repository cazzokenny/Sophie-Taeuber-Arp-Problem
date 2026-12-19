import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP11010 (w : Five) : Bool :=
  Nat.blt (dot ⟨3,3,0,1,1⟩ w) (dot ⟨0,0,3,0,0⟩ w) &&
  Nat.blt (dot ⟨2,0,0,1,1⟩ w) (dot ⟨0,1,1,0,0⟩ w) &&
  Nat.blt (dot ⟨5,0,0,0,5⟩ w) (dot ⟨0,7,1,1,0⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,1⟩ w) (dot ⟨0,0,1,1,0⟩ w)

theorem wallsP11010 (h : gets k P1 ⟨true,false,true,false⟩ w) :
    gateP11010 w = true := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := h
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have h0 : 0<(-a+c) := by omega
  have h1 : 0<(-b+d) := by omega
  have h2 : 0<(s+a) := by omega
  have h3 : 0<(s-c) := by omega
  have h4 : 0<(s+b) := by omega
  have h5 : 0<(s-d) := by omega
  have h6 : 0<(s+a+b) := by omega
  have h7 : 0<(s-c-d) := by omega
  have h8 : 0<(-a) := by omega
  have h9 : 0≤(b) := by omega
  have h10 : 0<(-c) := by omega
  have h11 : 0≤(d) := by omega
  simp only [gateP11010,Bool.and_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨3,3,0,1,1⟩ ⟨0,0,3,0,0⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-c)) + 4*((-b+d)*(s+a)) + 8*((-b+d)*(-c)) + 4*((s+a)*(-c)) + 6*((s+b)*(-c)) + 2*((s+a+b)*(-c)) + 4*((s-c-d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h10)) (Int.mul_pos (by decide) (Int.mul_pos h1 h2))) (Int.mul_pos (by decide) (Int.mul_pos h1 h10))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_pos (by decide) (Int.mul_pos h6 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h11)))
  · apply passLt paid ⟨2,0,0,1,1⟩ ⟨0,1,1,0,0⟩
    apply strictOf (g:=1) (y:=3*((-a+c)*(b)) + 4*((-b+d)*(-c)) + (s+a)*(b) + (s-c)*(b) + 2*((s-d)*(b)) + 2*((s+a+b)*(d)) + 2*((s-c-d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9)) (Int.mul_pos (by decide) (Int.mul_pos h1 h10))) (Int.mul_nonneg (Int.le_of_lt h2) h9)) (Int.mul_nonneg (Int.le_of_lt h3) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h11)))
  · apply passLt paid ⟨5,0,0,0,5⟩ ⟨0,7,1,1,0⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(s-d)) + 24*((-a+c)*(b)) + 24*((s+a)*(b)) + 6*((-c)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h9))) (Int.mul_pos (by decide) (Int.mul_pos h10 h10)))
  · apply passLt paid ⟨1,1,0,0,1⟩ ⟨0,0,1,1,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s-c-d)) + 2*((-b+d)*(-c)) + 4*((s+a)*(-c)) + 2*((s+b)*(-c)) + 2*((s-c-d)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h7)) (Int.mul_pos (by decide) (Int.mul_pos h1 h10))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_pos (by decide) (Int.mul_pos h7 h8)))

def passP11010 (k : Nat) := (orders k).filter gateP11010
theorem countP11010k10 : (passP11010 10).length=3 := by decide +kernel
theorem countP11010k11 : (passP11010 11).length=7 := by decide +kernel
theorem countP11010k13 : (passP11010 13).length=21 := by decide +kernel
theorem countP11010k17 : (passP11010 17).length=79 := by decide +kernel
#print axioms wallsP11010

end Gate66
