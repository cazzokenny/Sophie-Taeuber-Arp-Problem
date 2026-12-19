import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP20100 (w : Five) : Bool :=
  Nat.blt (dot ⟨1,1,0,0,1⟩ w) (dot ⟨0,0,1,0,0⟩ w) &&
  Nat.blt (dot ⟨5,0,0,0,5⟩ w) (dot ⟨0,7,1,1,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨0,1,0,0,1⟩ w) &&
  Nat.blt (dot ⟨5,0,0,11,0⟩ w) (dot ⟨0,7,1,0,13⟩ w) &&
  Nat.blt (dot ⟨3,0,0,1,3⟩ w) (dot ⟨0,3,1,0,0⟩ w)

theorem wallsP20100 (h : gets k P2 ⟨false,true,false,false⟩ w) :
    gateP20100 w = true := by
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
  have h8 : 0≤(b) := by omega
  have h9 : 0<(-c) := by omega
  have h11 : 0≤(a+d) := by omega
  simp only [gateP20100,Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨1,1,0,0,1⟩ ⟨0,0,1,0,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s-c-d)) + 3*((-b+d)*(-c)) + 2*((s+a)*(-c)) + 3*((s+b)*(-c)) + (s-d)*(-c))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h7)) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_pos (by decide) (Int.mul_pos h2 h9))) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos h5 h9))
  · apply passLt paid ⟨5,0,0,0,5⟩ ⟨0,7,1,1,0⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(s-d)) + 24*((-a+c)*(b)) + 24*((s+a)*(b)) + 6*((s-d)*(s-d)) + 6*((-c)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_pos (by decide) (Int.mul_pos h5 h5))) (Int.mul_pos (by decide) (Int.mul_pos h9 h9)))
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨0,1,0,0,1⟩
    apply strictOf (g:=1) (y:=(-a+c)*(-a+c) + 2*((-a+c)*(s+a+b)) + (-a+c)*(a+d) + 2*((s+a)*(a+d)) + (s-c)*(a+d) + 3*((s-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos h0 h0) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_nonneg (Int.le_of_lt h0) h11)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h11))) (Int.mul_nonneg (Int.le_of_lt h3) h11)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11)))
  · apply passLt paid ⟨5,0,0,11,0⟩ ⟨0,7,1,0,13⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(s+a+b)) + 12*((-a+c)*(b)) + 12*((-b+d)*(s+a)) + 12*((s+a)*(a+d)) + 12*((s-c)*(a+d)) + 36*((s-d)*(a+d)) + 6*((-c)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8))) (Int.mul_pos (by decide) (Int.mul_pos h1 h2))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11))) (Int.mul_pos (by decide) (Int.mul_pos h9 h9)))
  · apply passLt paid ⟨3,0,0,1,3⟩ ⟨0,3,1,0,0⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s-d)) + 8*((-a+c)*(b)) + 2*((-b+d)*(b)) + 4*((-b+d)*(-c)) + 8*((s+a)*(b)) + 2*((s+b)*(b)) + 2*((s-d)*(b)) + 2*((-c)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8))) (Int.mul_pos (by decide) (Int.mul_pos h9 h9)))

def passP20100 (k : Nat) := (orders k).filter gateP20100
theorem countP20100k10 : (passP20100 10).length=2 := by decide +kernel
theorem countP20100k11 : (passP20100 11).length=3 := by decide +kernel
theorem countP20100k13 : (passP20100 13).length=11 := by decide +kernel
theorem countP20100k17 : (passP20100 17).length=40 := by decide +kernel
#print axioms wallsP20100

end Gate66
