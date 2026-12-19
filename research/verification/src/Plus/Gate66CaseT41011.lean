import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT41011 (w : Five) : Bool :=
  Nat.blt (dot ⟨5,3,0,0,1⟩ w) (dot ⟨0,0,3,1,0⟩ w) &&
  Nat.blt (dot ⟨5,0,11,0,0⟩ w) (dot ⟨0,1,0,13,7⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,0⟩ w) (dot ⟨0,0,1,0,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,0,0⟩ w) (dot ⟨0,1,0,0,1⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,1⟩ w) (dot ⟨0,0,1,1,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨0,0,0,1,1⟩ w) &&
  Nat.blt (dot ⟨0,0,5,0,0⟩ w) (dot ⟨1,1,0,7,1⟩ w)

theorem wallsT41011 (h : gets k T4 ⟨true,false,true,true⟩ w) :
    gateT41011 w = true := by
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
  have h9 : 0≤(c) := by omega
  have h10 : 0<(-a-d) := by omega
  have h11 : 0<(-c-d) := by omega
  simp only [gateT41011,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨5,3,0,0,1⟩ ⟨0,0,3,1,0⟩
    apply strictOf (g:=1) (y:=(-a+c)*(s+a+b) + 3*((-a+c)*(-c-d)) + 4*((-b+d)*(s+a+b)) + 15*((-b+d)*(-c-d)) + 2*((s+b-c-d)*(-a-d)) + 12*((s+b)*(-c-d)) + (s+a+b)*(-a-d) + 5*((s-c-d)*(-c-d)) + 6*((c)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos h0 h6) (Int.mul_pos (by decide) (Int.mul_pos h0 h11))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h3 h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos h6 h10)) (Int.mul_pos (by decide) (Int.mul_pos h7 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 (Int.le_of_lt h10))))
  · apply passLt paid ⟨5,0,11,0,0⟩ ⟨0,1,0,13,7⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(s+a+b)) + 12*((-a+c)*(c)) + 12*((-b+d)*(s+a+b)) + 12*((-b+d)*(c)) + 12*((s+b)*(c)) + 12*((s-d)*(c)) + 36*((s-c-d)*(c)) + 6*((-a-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9))) (Int.mul_pos (by decide) (Int.mul_pos h10 h10)))
  · apply passLt paid ⟨1,1,0,0,0⟩ ⟨0,0,1,0,0⟩
    apply strictOf (g:=2) (y:=2*((-b+d)*(-b+d)) + 4*((-b+d)*(s+a+b)) + 9*((-b+d)*(-c-d)) + 9*((s+b)*(-c-d)) + (s-d)*(-c-d) + 2*((s-c-d)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h1)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos h5 h11)) (Int.mul_pos (by decide) (Int.mul_pos h7 h11)))
  · apply passLt paid ⟨1,0,0,0,0⟩ ⟨0,1,0,0,1⟩
    apply strictOf (g:=2) (y:=4*((-a+c)*(s+b)) + 2*((-b+d)*(-b+d)) + 9*((-b+d)*(s+a+b)) + 4*((-b+d)*(-c-d)) + 2*((s+a)*(s+a+b)) + 3*((s+b)*(s+a+b)) + (s-d)*(s+a+b))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h4)) (Int.mul_pos (by decide) (Int.mul_pos h1 h1))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos h5 h6))
  · apply passLt paid ⟨1,1,0,0,1⟩ ⟨0,0,1,1,0⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(-c-d)) + 2*((s+a)*(-a-d)) + 4*((s+b)*(-c-d)) + 2*((s-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h11)) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10)))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨0,0,0,1,1⟩
    apply strictOf (g:=1) (y:=(-b+d)*(-b+d) + 2*((-b+d)*(s+a+b)) + 2*((-b+d)*(c)) + 2*((s+b)*(c)) + 2*((s-d)*(c)) + 2*((s-c-d)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos h1 h1) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9)))
  · apply passLt paid ⟨0,0,5,0,0⟩ ⟨1,1,0,7,1⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-a+c)) + 12*((-a+c)*(s+a)) + 24*((s-c-d)*(c)) + 6*((-c-d)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h2))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9))) (Int.mul_pos (by decide) (Int.mul_pos h11 h11)))

def passT41011 (k : Nat) := (orders k).filter gateT41011
theorem countT41011k10 : (passT41011 10).length=2 := by decide +kernel
theorem countT41011k11 : (passT41011 11).length=5 := by decide +kernel
theorem countT41011k13 : (passT41011 13).length=15 := by decide +kernel
theorem countT41011k17 : (passT41011 17).length=62 := by decide +kernel
#print axioms wallsT41011

end Gate66
