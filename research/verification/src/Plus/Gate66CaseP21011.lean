import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP21011 (w : Five) : Bool :=
  Nat.blt (dot ⟨8,5,5,0,0⟩ w) (dot ⟨0,0,0,7,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,1⟩ w) (dot ⟨0,0,0,1,0⟩ w) &&
  Nat.blt (dot ⟨1,0,1,0,0⟩ w) (dot ⟨0,0,0,1,0⟩ w) &&
  Nat.blt (dot ⟨1,1,1,0,0⟩ w) (dot ⟨0,0,0,1,1⟩ w) &&
  Nat.blt (dot ⟨1,0,0,0,0⟩ w) (dot ⟨0,2,2,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,2,0,0⟩ w) (dot ⟨1,1,0,1,1⟩ w)

theorem wallsP21011 (h : gets k P2 ⟨true,false,true,true⟩ w) :
    gateP21011 w = true := by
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
  have h8 : 0<(-b) := by omega
  have h9 : 0≤(c) := by omega
  have h10 : 0<(-d) := by omega
  have h11 : 0<(-a-d) := by omega
  simp only [gateP21011,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨8,5,5,0,0⟩ ⟨0,0,0,7,1⟩
    apply strictOf (g:=1) (y:=24*((-a+c)*(-d)) + 6*((-b+d)*(-d)) + 18*((s-c)*(-d)) + 6*((s+b)*(-a-d)) + 6*((s-d)*(-d)) + 6*((s+a+b)*(-b)) + 6*((s+a+b)*(-a-d)) + 6*((s-c-d)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h10)) (Int.mul_pos (by decide) (Int.mul_pos h1 h10))) (Int.mul_pos (by decide) (Int.mul_pos h3 h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_pos (by decide) (Int.mul_pos h6 h11))) (Int.mul_pos (by decide) (Int.mul_pos h7 h8)))
  · apply passLt paid ⟨0,0,0,0,1⟩ ⟨0,0,0,1,0⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(-a-d)) + 2*((s+a)*(-a-d)) + (s+b)*(s+b) + 2*((s+b)*(-d)) + 2*((s-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h11)) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos h4 h4)) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_pos (by decide) (Int.mul_pos h5 h11)))
  · apply passLt paid ⟨1,0,1,0,0⟩ ⟨0,0,0,1,0⟩
    apply strictOf (g:=2) (y:=4*((-a+c)*(s+a+b)) + 5*((-a+c)*(-d)) + 2*((-a+c)*(-a-d)) + 3*((s+a)*(-d)) + 9*((s-c)*(-d)) + 2*((c)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_pos (by decide) (Int.mul_pos h0 h10))) (Int.mul_pos (by decide) (Int.mul_pos h0 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h3 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 (Int.le_of_lt h11))))
  · apply passLt paid ⟨1,1,1,0,0⟩ ⟨0,0,0,1,1⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(-d)) + 2*((s+a)*(-b)) + 4*((s-c)*(-d)) + 2*((s+a+b)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h10)) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h3 h10))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8)))
  · apply passLt paid ⟨1,0,0,0,0⟩ ⟨0,2,2,0,1⟩
    apply strictOf (g:=2) (y:=(-a+c)*(s+a+b) + 12*((-b+d)*(s-c)) + 8*((-b+d)*(s+a+b)) + 3*((s+a)*(s+a+b)) + (s-c)*(s+a+b) + 4*((s+b)*(s+b)) + 6*((s+b)*(s+a+b)) + 8*((s+b)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos h0 h6) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_pos h3 h6)) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11)))
  · apply passLt paid ⟨0,0,2,0,0⟩ ⟨1,1,0,1,1⟩
    apply strictOf (g:=1) (y:=3*((-b+d)*(c)) + 6*((s-c)*(-d)) + 3*((s+b)*(c)) + 3*((s-d)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9)) (Int.mul_pos (by decide) (Int.mul_pos h3 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9)))

def passP21011 (k : Nat) := (orders k).filter gateP21011
theorem countP21011k10 : (passP21011 10).length=9 := by decide +kernel
theorem countP21011k11 : (passP21011 11).length=20 := by decide +kernel
theorem countP21011k13 : (passP21011 13).length=49 := by decide +kernel
theorem countP21011k17 : (passP21011 17).length=192 := by decide +kernel
#print axioms wallsP21011

end Gate66
