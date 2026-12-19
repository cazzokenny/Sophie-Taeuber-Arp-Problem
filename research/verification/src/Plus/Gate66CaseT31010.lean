import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT31010 (w : Five) : Bool :=
  Nat.blt (dot ⟨1,0,0,1,1⟩ w) (dot ⟨0,1,0,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨0,0,1,0,0⟩ w) &&
  Nat.blt (dot ⟨3,0,1,2,2⟩ w) (dot ⟨0,3,0,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨1,1,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,5,5⟩ w) (dot ⟨7,1,7,0,0⟩ w)

theorem wallsT31010 (h : gets k T3 ⟨true,false,true,false⟩ w) :
    gateT31010 w = true := by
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
  have h9 : 0≤(b) := by omega
  have h10 : 0<(-c) := by omega
  have h11 : 0≤(c+d) := by omega
  simp only [gateT31010,Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨1,0,0,1,1⟩ ⟨0,1,0,0,0⟩
    apply strictOf (g:=2) (y:=4*((-a+c)*(b)) + 2*((-b+d)*(s+b-c-d)) + 5*((-b+d)*(b)) + 4*((s+a)*(b)) + 2*((s+b-c-d)*(c+d)) + 3*((s+b)*(b)) + 3*((s-d)*(b)) + 2*((s-d)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9)) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10)))
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨0,0,1,0,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-c)) + 2*((s+a)*(s-c-d)) + (s-d)*(-c) + 3*((s-c-d)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h10)) (Int.mul_pos (by decide) (Int.mul_pos h2 h7))) (Int.mul_pos h5 h10)) (Int.mul_pos (by decide) (Int.mul_pos h7 h10)))
  · apply passLt paid ⟨3,0,1,2,2⟩ ⟨0,3,0,0,0⟩
    apply strictOf (g:=1) (y:=8*((-a+c)*(b)) + 2*((-b+d)*(s+a+b)) + 7*((-b+d)*(b)) + 8*((s+a)*(b)) + 4*((s+b-c-d)*(c+d)) + 3*((s+b)*(b)) + (s-d)*(b) + 2*((s-d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (Int.le_of_lt h5) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11)))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨1,1,0,0,1⟩
    apply strictOf (g:=1) (y:=3*((-b+d)*(c+d)) + 2*((s+a)*(s-d)) + 3*((s+b)*(c+d)) + (s-d)*(c+d) + 2*((s-c-d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11)) (Int.mul_pos (by decide) (Int.mul_pos h2 h5))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_nonneg (Int.le_of_lt h5) h11)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h11)))
  · apply passLt paid ⟨0,0,0,5,5⟩ ⟨7,1,7,0,0⟩
    apply strictOf (g:=1) (y:=24*((-b+d)*(-a)) + 6*((s+b-c-d)*(s+b-c-d)) + 24*((s-d)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h8)) (Int.mul_pos (by decide) (Int.mul_pos h3 h3))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10)))

def passT31010 (k : Nat) := (orders k).filter gateT31010
theorem countT31010k10 : (passT31010 10).length=2 := by decide +kernel
theorem countT31010k11 : (passT31010 11).length=5 := by decide +kernel
theorem countT31010k13 : (passT31010 13).length=15 := by decide +kernel
theorem countT31010k17 : (passT31010 17).length=70 := by decide +kernel
#print axioms wallsT31010

end Gate66
