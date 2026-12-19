import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP31011 (w : Five) : Bool :=
  Nat.blt (dot ⟨0,0,0,0,1⟩ w) (dot ⟨0,0,0,1,0⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,0⟩ w) (dot ⟨0,0,2,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨1,1,1,0,0⟩ w) &&
  Nat.blt (dot ⟨3,0,0,0,0⟩ w) (dot ⟨0,3,0,1,2⟩ w) &&
  Nat.blt (dot ⟨0,1,0,0,1⟩ w) (dot ⟨0,0,1,1,0⟩ w) &&
  Nat.blt (dot ⟨0,1,0,0,0⟩ w) (dot ⟨1,0,0,1,1⟩ w) &&
  Nat.blt (dot ⟨2,0,0,0,0⟩ w) (dot ⟨0,1,1,0,2⟩ w) &&
  Nat.blt (dot ⟨2,5,0,0,0⟩ w) (dot ⟨0,0,7,1,1⟩ w) &&
  Nat.blt (dot ⟨0,2,0,0,0⟩ w) (dot ⟨1,0,1,1,1⟩ w)

theorem wallsP31011 (h : gets k P3 ⟨true,false,true,true⟩ w) :
    gateP31011 w = true := by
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
  have h9 : 0≤(d) := by omega
  have h10 : 0<(-a-d) := by omega
  have h11 : 0<(-b-c) := by omega
  simp only [gateP31011,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨0,0,0,0,1⟩ ⟨0,0,0,1,0⟩
    apply strictOf (g:=1) (y:=(-b+d)*(-a-d) + 3*((s+a)*(-a-d)) + (s+b)*(-a-d) + 2*((s-d)*(-a-d)) + (s+a+b)*(s+a+b))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos h1 h10) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos h4 h10)) (Int.mul_pos (by decide) (Int.mul_pos h5 h10))) (Int.mul_pos h6 h6))
  · apply passLt paid ⟨1,1,0,0,0⟩ ⟨0,0,2,0,1⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(s+a+b)) + 5*((-b+d)*(-b-c)) + (s+a)*(s+a+b) + 5*((s+b)*(-b-c)) + (s-d)*(-b-c) + (s+a+b)*(-b) + 2*((s-c-d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos h2 h6)) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos h5 h11)) (Int.mul_pos h6 h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9)))
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨1,1,1,0,0⟩
    apply strictOf (g:=1) (y:=3*((-a+c)*(d)) + (s+a)*(d) + 3*((s-c)*(d)) + 2*((s-d)*(d)) + (s+a+b)*(s+a+b))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9)) (Int.mul_nonneg (Int.le_of_lt h2) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_pos h6 h6))
  · apply passLt paid ⟨3,0,0,0,0⟩ ⟨0,3,0,1,2⟩
    apply strictOf (g:=1) (y:=11*((-a+c)*(s+a+b)) + 6*((-a+c)*(-a-d)) + 2*((-b+d)*(s+a+b)) + 5*((s+a)*(s+a+b)) + 5*((s+a)*(-b-c)) + 5*((s+b)*(s+a+b)) + 2*((s+b)*(-a-d)) + (-b)*(-b-c) + (-a-d)*(-a-d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_pos (by decide) (Int.mul_pos h0 h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_pos h8 h11)) (Int.mul_pos h10 h10))
  · apply passLt paid ⟨0,1,0,0,1⟩ ⟨0,0,1,1,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-a-d)) + 2*((-a+c)*(-b-c)) + 4*((s+a)*(-a-d)) + 2*((s-c)*(-b-c)) + 2*((s+b)*(-b-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h10)) (Int.mul_pos (by decide) (Int.mul_pos h0 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h3 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11)))
  · apply passLt paid ⟨0,1,0,0,0⟩ ⟨1,0,0,1,1⟩
    apply strictOf (g:=1) (y:=3*((-a+c)*(-b)) + 3*((s+a)*(-b)) + 3*((s+b)*(-b)) + (s-d)*(-b-c) + (s+a+b)*(s-c-d) + (s-c-d)*(-a-d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h8)) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_pos h5 h11)) (Int.mul_pos h6 h7)) (Int.mul_pos h7 h10))
  · apply passLt paid ⟨2,0,0,0,0⟩ ⟨0,1,1,0,2⟩
    apply strictOf (g:=1) (y:=(-a+c)*(s+a+b) + 8*((-b+d)*(s+a+b)) + 5*((-b+d)*(-b-c)) + 3*((s+a)*(s+a+b)) + (s+a)*(-b-c) + 2*((s+b)*(s+a+b)) + 3*((s+b)*(-a-d)) + (s-c-d)*(d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos h0 h6) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_pos h2 h11)) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_nonneg (Int.le_of_lt h7) h9))
  · apply passLt paid ⟨2,5,0,0,0⟩ ⟨0,0,7,1,1⟩
    apply strictOf (g:=1) (y:=6*((-b+d)*(s+a+b)) + 6*((-b+d)*(s-c-d)) + 12*((-b+d)*(-b-c)) + 24*((s+b)*(-b-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11)))
  · apply passLt paid ⟨0,2,0,0,0⟩ ⟨1,0,1,1,1⟩
    apply strictOf (g:=1) (y:=3*((-a+c)*(-b)) + 3*((s+a)*(-b)) + 3*((s-c)*(-b)) + 6*((s+b)*(-b-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h8)) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h3 h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11)))

def passP31011 (k : Nat) := (orders k).filter gateP31011
theorem countP31011k10 : (passP31011 10).length=16 := by decide +kernel
theorem countP31011k11 : (passP31011 11).length=25 := by decide +kernel
theorem countP31011k13 : (passP31011 13).length=59 := by decide +kernel
theorem countP31011k17 : (passP31011 17).length=218 := by decide +kernel
#print axioms wallsP31011

end Gate66
