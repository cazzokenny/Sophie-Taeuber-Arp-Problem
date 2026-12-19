import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT21000 (w : Five) : Bool :=
  Nat.blt (dot ⟨11,0,0,0,5⟩ w) (dot ⟨0,15,11,5,0⟩ w) &&
  Nat.blt (dot ⟨1,0,1,0,0⟩ w) (dot ⟨0,2,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,1,0,0,0⟩ w) (dot ⟨1,0,1,1,1⟩ w) &&
  Nat.blt (dot ⟨1,0,0,3,0⟩ w) (dot ⟨0,1,1,0,3⟩ w) &&
  Nat.blt (dot ⟨0,0,1,1,0⟩ w) (dot ⟨1,1,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨0,0,0,0,2⟩ w) &&
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨1,1,1,0,0⟩ w) &&
  Nat.blt (dot ⟨5,0,17,0,2⟩ w) (dot ⟨0,28,0,46,0⟩ w) &&
  Nat.blt (dot ⟨0,5,0,0,0⟩ w) (dot ⟨7,0,1,7,7⟩ w) &&
  Nat.blt (dot ⟨3,0,1,9,0⟩ w) (dot ⟨0,3,0,0,13⟩ w) &&
  Nat.blt (dot ⟨1,0,0,0,1⟩ w) (dot ⟨0,1,3,3,0⟩ w) &&
  Nat.blt (dot ⟨0,1,1,0,0⟩ w) (dot ⟨5,0,0,2,2⟩ w) &&
  Nat.blt (dot ⟨29,0,0,0,11⟩ w) (dot ⟨0,37,37,7,0⟩ w)

theorem wallsT21000 (h : gets k T2 ⟨true,false,false,false⟩ w) :
    gateT21000 w = true := by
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
  have h10 : 0≤(a+d) := by omega
  have h11 : 0≤(c+d) := by omega
  simp only [gateT21000,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨11,0,0,0,5⟩ ⟨0,15,11,5,0⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(-a+c)) + 16*((-a+c)*(s+b-c-d)) + 8*((-a+c)*(s-d)) + 18*((-a+c)*(s+a+b)) + 35*((-b+d)*(s+b-c-d)) + 10*((s+a)*(s+b-c-d)) + 17*((s+b-c-d)*(s+b)) + 7*((s+b-c-d)*(s-d)) + 12*((s+b)*(s+a+b)) + 6*((s+a+b)*(d)) + 6*((a+d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_pos (by decide) (Int.mul_pos h0 h5))) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h2 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos (by decide) (Int.mul_pos h3 h5))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h10)))
  · apply passLt paid ⟨1,0,1,0,0⟩ ⟨0,2,0,0,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+b)) + 4*((-b+d)*(s+a+b)) + 3*((s+b-c-d)*(c+d)) + 2*((s+b)*(s+a+b)) + (s+b)*(c+d) + 2*((s-d)*(s+a+b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h4)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (Int.le_of_lt h4) h11)) (Int.mul_pos (by decide) (Int.mul_pos h5 h6)))
  · apply passLt paid ⟨0,1,0,0,0⟩ ⟨1,0,1,1,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-b)) + 2*((-b+d)*(-b)) + 2*((s+a)*(-b)) + 2*((s+b)*(-b)) + 2*((s-c-d)*(s-c-d)) + 2*((-b)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_pos (by decide) (Int.mul_pos h7 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11)))
  · apply passLt paid ⟨1,0,0,3,0⟩ ⟨0,1,1,0,3⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(s+b-c-d)) + 4*((-b+d)*(a+d)) + 12*((s-d)*(a+d)) + 4*((s+a+b)*(d)) + 4*((-b)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h3)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h10)))
  · apply passLt paid ⟨0,0,1,1,0⟩ ⟨1,1,0,0,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-a+c)) + 4*((-a+c)*(-b+d)) + 4*((-a+c)*(s+b-c-d)) + 2*((-a+c)*(a+d)) + 3*((-b+d)*(a+d)) + 3*((s+b)*(a+d)) + 3*((s-d)*(a+d)) + 2*((s-c-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h1))) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨0,0,0,0,2⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(s+a)) + (-b+d)*(a+d) + (s+b)*(a+d) + 5*((s-d)*(a+d)) + 2*((s+a+b)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h2)) (Int.mul_nonneg (Int.le_of_lt h1) h10)) (Int.mul_nonneg (Int.le_of_lt h4) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8)))
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨1,1,1,0,0⟩
    apply strictOf (g:=6) (y:=16*((-a+c)*(d)) + 4*((-a+c)*(a+d)) + 11*((-b+d)*(d)) + 4*((s+b-c-d)*(a+d)) + 2*((s+b)*(s+b)) + 7*((s+b)*(d)) + 9*((s-d)*(d)) + 4*((s+a+b)*(s+a+b)) + 16*((s-c-d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_pos (by decide) (Int.mul_pos h6 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9)))
  · apply passLt paid ⟨5,0,17,0,2⟩ ⟨0,28,0,46,0⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-b+d)) + 63*((-a+c)*(s+b)) + 39*((-a+c)*(s-d)) + 45*((-a+c)*(s-c-d)) + 51*((s+a)*(s+b-c-d)) + 12*((s+b-c-d)*(s-d)) + 3*((s+b-c-d)*(-b)) + 66*((s-d)*(s-d)) + 69*((s+a+b)*(d)) + 6*((s+a+b)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_pos (by decide) (Int.mul_pos h0 h5))) (Int.mul_pos (by decide) (Int.mul_pos h0 h7))) (Int.mul_pos (by decide) (Int.mul_pos h2 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h5))) (Int.mul_pos (by decide) (Int.mul_pos h3 h8))) (Int.mul_pos (by decide) (Int.mul_pos h5 h5))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h11)))
  · apply passLt paid ⟨0,5,0,0,0⟩ ⟨7,0,1,7,7⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(-b)) + 12*((-b+d)*(-b)) + 12*((s+a)*(-b)) + 12*((s+b)*(-b)) + 12*((s-d)*(s-c-d)) + 12*((-b)*(c+d)) + 6*((c+d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_pos (by decide) (Int.mul_pos h5 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h11 h11)))
  · apply passLt paid ⟨3,0,1,9,0⟩ ⟨0,3,0,0,13⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s+a+b)) + 16*((-b+d)*(s+a+b)) + 12*((-b+d)*(a+d)) + 4*((s+a)*(a+d)) + 4*((s+b-c-d)*(c+d)) + 40*((s-d)*(a+d)) + 4*((s-c-d)*(-b)) + 4*((s-c-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_pos (by decide) (Int.mul_pos h7 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))
  · apply passLt paid ⟨1,0,0,0,1⟩ ⟨0,1,3,3,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+b-c-d)) + 8*((-a+c)*(s-d)) + 2*((-b+d)*(s+b-c-d)) + 2*((s+a)*(s+b-c-d)) + 2*((s+b-c-d)*(s+b)) + 2*((s+b-c-d)*(c+d)) + 6*((s-c-d)*(s-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_pos (by decide) (Int.mul_pos h0 h5))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h2 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h7 h7)))
  · apply passLt paid ⟨0,1,1,0,0⟩ ⟨5,0,0,2,2⟩
    apply strictOf (g:=2) (y:=12*((-a+c)*(-b+d)) + 15*((-b+d)*(-b)) + 12*((-b+d)*(c+d)) + 9*((s+b)*(-b)) + 6*((s-d)*(s-d)) + 3*((s-d)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h1 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_pos (by decide) (Int.mul_pos h5 h5))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8)))
  · apply passLt paid ⟨29,0,0,0,11⟩ ⟨0,37,37,7,0⟩
    apply strictOf (g:=1) (y:=24*((-a+c)*(-a+c)) + 6*((-a+c)*(s+b-c-d)) + 84*((-a+c)*(s+a+b)) + 90*((-b+d)*(s+b-c-d)) + 42*((s+a)*(s+b-c-d)) + 66*((s+b-c-d)*(s+b)) + 18*((s+b-c-d)*(c+d)) + 24*((s-d)*(d)) + 6*((s+a+b)*(s+a+b)) + 54*((a+d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h2 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_pos (by decide) (Int.mul_pos h6 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h10)))

def passT21000 (k : Nat) := (orders k).filter gateT21000
theorem countT21000k10 : (passT21000 10).length=34 := by decide +kernel
theorem countT21000k11 : (passT21000 11).length=66 := by decide +kernel
theorem countT21000k13 : (passT21000 13).length=147 := by decide +kernel
theorem countT21000k17 : (passT21000 17).length=481 := by decide +kernel
#print axioms wallsT21000

end Gate66
