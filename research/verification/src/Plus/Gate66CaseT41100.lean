import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT41100 (w : Five) : Bool :=
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨0,0,1,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨0,0,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,5,2⟩ w) (dot ⟨1,1,4,0,0⟩ w) &&
  Nat.blt (dot ⟨5,0,2,0,0⟩ w) (dot ⟨0,7,0,1,4⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,1⟩ w) (dot ⟨2,2,0,2,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,1,0⟩ w) (dot ⟨1,1,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,5,0,0,0⟩ w) (dot ⟨7,0,1,7,7⟩ w) &&
  Nat.blt (dot ⟨5,0,0,0,2⟩ w) (dot ⟨0,7,4,1,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,5,5⟩ w) (dot ⟨7,1,7,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,5,0⟩ w) (dot ⟨1,1,1,0,1⟩ w) &&
  Nat.blt (dot ⟨1,0,0,1,1⟩ w) (dot ⟨0,1,3,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,5,17,0⟩ w) (dot ⟨1,7,0,0,13⟩ w)

theorem wallsT41100 (h : gets k T4 ⟨true,true,false,false⟩ w) :
    gateT41100 w = true := by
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
  have h9 : 0<(-c) := by omega
  have h10 : 0≤(a+d) := by omega
  have h11 : 0≤(c+d) := by omega
  simp only [gateT41100,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨0,0,1,0,0⟩
    apply strictOf (g:=1) (y:=(-b+d)*(-c) + (s+b)*(-c) + 3*((s-d)*(-c)) + 2*((s-d)*(a+d)) + (s-c-d)*(s-c-d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos h1 h9) (Int.mul_pos h4 h9)) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_pos h7 h7))
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩
    apply strictOf (g:=1) (y:=(-b+d)*(a+d) + (s+a)*(-b) + (s+b)*(a+d) + 2*((s-d)*(-c)) + 3*((s-d)*(a+d)) + (s+a+b)*(-b))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (Int.le_of_lt h1) h10) (Int.mul_pos h2 h8)) (Int.mul_nonneg (Int.le_of_lt h4) h10)) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_pos h6 h8))
  · apply passLt paid ⟨0,0,0,5,2⟩ ⟨1,1,4,0,0⟩
    apply strictOf (g:=2) (y:=24*((-a+c)*(-c)) + 12*((-a+c)*(c+d)) + 9*((-b+d)*(-c)) + 6*((s+b-c-d)*(s+a+b)) + 6*((s+b-c-d)*(a+d)) + 3*((s+b)*(-c)) + 21*((s-d)*(-c)) + 18*((s-c-d)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h11))) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_pos (by decide) (Int.mul_pos h3 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_pos (by decide) (Int.mul_pos h7 h9)))
  · apply passLt paid ⟨5,0,2,0,0⟩ ⟨0,7,0,1,4⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-a+c)) + 12*((-a+c)*(s+a+b)) + 15*((-b+d)*(s+a+b)) + 6*((s+a)*(s+a+b)) + 3*((s+b-c-d)*(s+b)) + 15*((s+b-c-d)*(c+d)) + 3*((s+b)*(s+a+b)) + 3*((s-d)*(s+a+b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6)))
  · apply passLt paid ⟨0,0,1,0,1⟩ ⟨2,2,0,2,0⟩
    apply strictOf (g:=2) (y:=9*((-a+c)*(-b+d)) + 6*((-a+c)*(s+a)) + 9*((-a+c)*(s+b)) + 9*((-a+c)*(s-c-d)) + 6*((s+a+b)*(s+a+b)) + 6*((-c)*(-c)) + 15*((-c)*(a+d)) + 9*((-c)*(c+d)) + 6*((c+d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h2))) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_pos (by decide) (Int.mul_pos h0 h7))) (Int.mul_pos (by decide) (Int.mul_pos h6 h6))) (Int.mul_pos (by decide) (Int.mul_pos h9 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h9) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h9) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h11 h11)))
  · apply passLt paid ⟨0,0,1,1,0⟩ ⟨1,1,0,0,1⟩
    apply strictOf (g:=1) (y:=(-a+c)*(-c) + 3*((-b+d)*(c+d)) + 3*((s+b)*(c+d)) + 3*((s-d)*(a+d)) + (s-c-d)*(a+d) + (s-c-d)*(c+d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos h0 h9) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_nonneg (Int.le_of_lt h7) h10)) (Int.mul_nonneg (Int.le_of_lt h7) h11))
  · apply passLt paid ⟨0,5,0,0,0⟩ ⟨7,0,1,7,7⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(-b)) + 12*((-b+d)*(-b)) + 12*((s+a)*(-b)) + 12*((s+b)*(-b)) + 6*((s-d)*(s-d)) + 12*((-b)*(c+d)) + 6*((c+d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_pos (by decide) (Int.mul_pos h5 h5))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h11 h11)))
  · apply passLt paid ⟨5,0,0,0,2⟩ ⟨0,7,4,1,0⟩
    apply strictOf (g:=2) (y:=12*((-a+c)*(-a+c)) + 24*((-a+c)*(s+b-c-d)) + 12*((-a+c)*(s+a+b)) + 33*((-b+d)*(s+b-c-d)) + 3*((s+b-c-d)*(s+b)) + 9*((s+b-c-d)*(s-d)) + 6*((s+b-c-d)*(s-c-d)) + 24*((s+b)*(s+a+b)) + 12*((s+a+b)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos (by decide) (Int.mul_pos h3 h5))) (Int.mul_pos (by decide) (Int.mul_pos h3 h7))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h6 h9)))
  · apply passLt paid ⟨0,0,0,5,5⟩ ⟨7,1,7,0,0⟩
    apply strictOf (g:=1) (y:=24*((-a+c)*(-b+d)) + 24*((-b+d)*(-c)) + 6*((s+b-c-d)*(s+b-c-d)) + 24*((s-d)*(-c)) + 6*((-b)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_pos (by decide) (Int.mul_pos h3 h3))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_pos (by decide) (Int.mul_pos h8 h8)))
  · apply passLt paid ⟨0,0,0,5,0⟩ ⟨1,1,1,0,1⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-c)) + 3*((-b+d)*(-c)) + 6*((s+a)*(-c)) + 3*((s+b)*(-c)) + 3*((s-d)*(-c)) + 12*((s-d)*(a+d)) + 6*((c+d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h9)) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_pos (by decide) (Int.mul_pos h2 h9))) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h11 h11)))
  · apply passLt paid ⟨1,0,0,1,1⟩ ⟨0,1,3,0,0⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(s+b-c-d)) + 4*((s+b-c-d)*(s+b)) + 4*((s-d)*(-c)) + 2*((s-c-d)*(s-c-d)) + 4*((-b)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h3)) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_pos (by decide) (Int.mul_pos h7 h7))) (Int.mul_pos (by decide) (Int.mul_pos h8 h9)))
  · apply passLt paid ⟨0,0,5,17,0⟩ ⟨1,7,0,0,13⟩
    apply strictOf (g:=1) (y:=12*((-b+d)*(s+a+b)) + 12*((-b+d)*(a+d)) + 12*((s+b)*(c+d)) + 12*((s-d)*(-c)) + 60*((s-d)*(a+d)) + 24*((-c)*(c+d)) + 12*((c+d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h9) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h11 h11)))

def passT41100 (k : Nat) := (orders k).filter gateT41100
theorem countT41100k10 : (passT41100 10).length=9 := by decide +kernel
theorem countT41100k11 : (passT41100 11).length=17 := by decide +kernel
theorem countT41100k13 : (passT41100 13).length=44 := by decide +kernel
theorem countT41100k17 : (passT41100 17).length=143 := by decide +kernel
#print axioms wallsT41100

end Gate66
