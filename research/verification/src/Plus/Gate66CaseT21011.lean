import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT21011 (w : Five) : Bool :=
  Nat.blt (dot ⟨1,1,0,0,1⟩ w) (dot ⟨0,0,1,1,0⟩ w) &&
  Nat.blt (dot ⟨7,0,1,0,0⟩ w) (dot ⟨0,5,0,1,3⟩ w) &&
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨1,1,1,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,3⟩ w) (dot ⟨1,1,0,3,0⟩ w) &&
  Nat.blt (dot ⟨5,3,0,0,1⟩ w) (dot ⟨0,0,5,1,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,2⟩ w) (dot ⟨3,3,0,1,0⟩ w) &&
  Nat.blt (dot ⟨5,5,0,0,0⟩ w) (dot ⟨0,0,7,1,1⟩ w) &&
  Nat.blt (dot ⟨5,0,0,0,0⟩ w) (dot ⟨0,1,1,1,1⟩ w) &&
  Nat.blt (dot ⟨3,0,1,0,0⟩ w) (dot ⟨0,3,0,1,1⟩ w) &&
  Nat.blt (dot ⟨0,11,0,0,0⟩ w) (dot ⟨19,0,1,7,13⟩ w)

theorem wallsT21011 (h : gets k T2 ⟨true,false,true,true⟩ w) :
    gateT21011 w = true := by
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
  have h8 : 0<(-b) := by omega
  have h9 : 0≤(d) := by omega
  have h10 : 0<(-a-d) := by omega
  have h11 : 0<(-c-d) := by omega
  simp only [gateT21011,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨1,1,0,0,1⟩ ⟨0,0,1,1,0⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(-c-d)) + 2*((s+a)*(-a-d)) + 4*((s+b)*(-c-d)) + 2*((s-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h11)) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10)))
  · apply passLt paid ⟨7,0,1,0,0⟩ ⟨0,5,0,1,3⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(-a+c)) + 4*((-a+c)*(s+b-c-d)) + 8*((-a+c)*(s+a+b)) + 4*((-a+c)*(-a-d)) + 17*((-b+d)*(s+a+b)) + 4*((-b+d)*(-c-d)) + 2*((s+a)*(s+a+b)) + 7*((s+b)*(s+a+b)) + 5*((s-d)*(s+a+b)) + 8*((-b)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h0 h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h8 h11)))
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨1,1,1,0,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(d)) + 2*((-b+d)*(d)) + 2*((s+b)*(d)) + 2*((s-d)*(d)) + (s+a+b)*(s+a+b) + 2*((s-c-d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_pos h6 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9)))
  · apply passLt paid ⟨0,0,1,0,3⟩ ⟨1,1,0,3,0⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(-b+d)) + 4*((-a+c)*(s+b)) + 10*((s+a)*(-a-d)) + 6*((s-d)*(-a-d)) + 4*((s+a+b)*(s+a+b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10))) (Int.mul_pos (by decide) (Int.mul_pos h6 h6)))
  · apply passLt paid ⟨5,3,0,0,1⟩ ⟨0,0,5,1,0⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(s+a+b)) + 20*((-b+d)*(-c-d)) + 4*((s+a)*(d)) + 16*((s+b)*(-c-d)) + 4*((s+a+b)*(-a-d)) + 4*((d)*(d)) + 2*((-a-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h9))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h6 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 h9))) (Int.mul_pos (by decide) (Int.mul_pos h10 h10)))
  · apply passLt paid ⟨0,0,1,0,2⟩ ⟨3,3,0,1,0⟩
    apply strictOf (g:=1) (y:=8*((-a+c)*(-b+d)) + 8*((-a+c)*(s+b)) + 6*((-b+d)*(d)) + 3*((s+a)*(-a-d)) + 5*((s+b)*(s+a+b)) + (s+a+b)*(d) + 5*((-b)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (Int.le_of_lt h6) h9)) (Int.mul_pos (by decide) (Int.mul_pos h8 h10)))
  · apply passLt paid ⟨5,5,0,0,0⟩ ⟨0,0,7,1,1⟩
    apply strictOf (g:=1) (y:=6*((-b+d)*(s+a)) + 6*((-b+d)*(s+a+b)) + 6*((-b+d)*(d)) + 24*((-b+d)*(-c-d)) + 24*((s+b)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h2)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11)))
  · apply passLt paid ⟨5,0,0,0,0⟩ ⟨0,1,1,1,1⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(s+a+b)) + 6*((-b+d)*(s+a+b)) + 12*((-b+d)*(-c-d)) + 6*((s+a+b)*(s-c-d)) + 6*((-a-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h6 h7))) (Int.mul_pos (by decide) (Int.mul_pos h10 h10)))
  · apply passLt paid ⟨3,0,1,0,0⟩ ⟨0,3,0,1,1⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s+b)) + 4*((-a+c)*(s-d)) + 8*((-b+d)*(s+a+b)) + 4*((s+b)*(s+a+b)) + 4*((s-d)*(s+a+b)) + 8*((-b)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h4)) (Int.mul_pos (by decide) (Int.mul_pos h0 h5))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h8 h11)))
  · apply passLt paid ⟨0,11,0,0,0⟩ ⟨19,0,1,7,13⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(-b+d)) + 24*((-a+c)*(-b)) + 30*((-b+d)*(-b)) + 6*((s+a)*(s+a)) + 24*((s+a)*(-b)) + 24*((s+b)*(-b)) + 24*((s+a+b)*(-c-d)) + 6*((-b)*(d)) + 24*((-a-d)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h8))) (Int.mul_pos (by decide) (Int.mul_pos h1 h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_pos (by decide) (Int.mul_pos h6 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h9))) (Int.mul_pos (by decide) (Int.mul_pos h10 h11)))

def passT21011 (k : Nat) := (orders k).filter gateT21011
theorem countT21011k10 : (passT21011 10).length=5 := by decide +kernel
theorem countT21011k11 : (passT21011 11).length=10 := by decide +kernel
theorem countT21011k13 : (passT21011 13).length=25 := by decide +kernel
theorem countT21011k17 : (passT21011 17).length=82 := by decide +kernel
#print axioms wallsT21011

end Gate66
