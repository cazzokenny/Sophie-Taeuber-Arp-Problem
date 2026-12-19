import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP30001 (w : Five) : Bool :=
  Nat.blt (dot ⟨5,0,0,2,5⟩ w) (dot ⟨0,4,1,0,0⟩ w) &&
  Nat.blt (dot ⟨1,4,0,0,1⟩ w) (dot ⟨0,0,5,2,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,1,0⟩ w) (dot ⟨0,1,0,0,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,0,1⟩ w) (dot ⟨0,1,0,0,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,3,0⟩ w) (dot ⟨0,1,0,0,4⟩ w) &&
  Nat.blt (dot ⟨0,1,0,0,0⟩ w) (dot ⟨0,0,1,1,0⟩ w)

theorem wallsP30001 (h : gets k P3 ⟨false,false,false,true⟩ w) :
    gateP30001 w = true := by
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
  have h9 : 0≤(d) := by omega
  have h10 : 0≤(a+d) := by omega
  have h11 : 0<(-b-c) := by omega
  simp only [gateP30001,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨5,0,0,2,5⟩ ⟨0,4,1,0,0⟩
    apply strictOf (g:=2) (y:=12*((-a+c)*(s-c-d)) + 21*((-a+c)*(b)) + 12*((-b+d)*(b)) + 33*((s+a)*(b)) + 9*((s-c)*(b)) + 6*((s+b)*(b)) + 12*((a+d)*(-b-c)) + 12*((-b-c)*(-b-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h7)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 (Int.le_of_lt h11)))) (Int.mul_pos (by decide) (Int.mul_pos h11 h11)))
  · apply passLt paid ⟨1,4,0,0,1⟩ ⟨0,0,5,2,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s-d)) + 4*((-a+c)*(s-c-d)) + 6*((-b+d)*(-b-c)) + 4*((s+a)*(-b-c)) + 4*((s-c)*(-b-c)) + 16*((s+b)*(-b-c)) + (b)*(b) + 2*((b)*(d)) + 4*((b)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_pos (by decide) (Int.mul_pos h0 h7))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos (by decide) (Int.mul_pos h3 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_nonneg h8 h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg h8 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h8 h10)))
  · apply passLt paid ⟨1,0,0,1,0⟩ ⟨0,1,0,0,0⟩
    apply strictOf (g:=2) (y:=4*((-a+c)*(s+a+b)) + 5*((-a+c)*(b)) + 5*((s+a)*(b)) + 4*((s+a)*(a+d)) + (s-c)*(b) + 2*((s+b)*(b)) + 4*((s-c-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h10))) (Int.mul_nonneg (Int.le_of_lt h3) h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))
  · apply passLt paid ⟨1,0,0,0,1⟩ ⟨0,1,0,0,0⟩
    apply strictOf (g:=2) (y:=4*((-a+c)*(s-d)) + 8*((-a+c)*(b)) + (-b+d)*(b) + 8*((s+a)*(b)) + 3*((s+b)*(b)) + 2*((s-d)*(s-d)) + (s-d)*(b))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8))) (Int.mul_nonneg (Int.le_of_lt h1) h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_pos (by decide) (Int.mul_pos h5 h5))) (Int.mul_nonneg (Int.le_of_lt h5) h8))
  · apply passLt paid ⟨1,0,0,3,0⟩ ⟨0,1,0,0,4⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+a+b)) + 2*((-a+c)*(b)) + 4*((-b+d)*(s+a)) + 2*((-b+d)*(a+d)) + 2*((s+a)*(a+d)) + 2*((s-c)*(a+d)) + 12*((s-d)*(a+d)) + (b)*(b) + 2*((b)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8))) (Int.mul_pos (by decide) (Int.mul_pos h1 h2))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_nonneg h8 h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg h8 h9)))
  · apply passLt paid ⟨0,1,0,0,0⟩ ⟨0,0,1,1,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s-d)) + 2*((-b+d)*(-b-c)) + 4*((s+b)*(-b-c)) + (s-d)*(s-d) + 2*((s-d)*(-b-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos h5 h5)) (Int.mul_pos (by decide) (Int.mul_pos h5 h11)))

def passP30001 (k : Nat) := (orders k).filter gateP30001
theorem countP30001k10 : (passP30001 10).length=1 := by decide +kernel
theorem countP30001k11 : (passP30001 11).length=3 := by decide +kernel
theorem countP30001k13 : (passP30001 13).length=8 := by decide +kernel
theorem countP30001k17 : (passP30001 17).length=35 := by decide +kernel
#print axioms wallsP30001

end Gate66
