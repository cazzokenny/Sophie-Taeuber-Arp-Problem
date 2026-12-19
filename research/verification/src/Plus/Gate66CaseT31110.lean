import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT31110 (w : Five) : Bool :=
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨0,0,1,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨0,1,0,0,0⟩ w) &&
  Nat.blt (dot ⟨1,0,1,1,0⟩ w) (dot ⟨0,2,0,0,2⟩ w) &&
  Nat.blt (dot ⟨0,0,0,2,1⟩ w) (dot ⟨1,1,1,0,0⟩ w) &&
  Nat.blt (dot ⟨0,5,0,0,0⟩ w) (dot ⟨7,0,1,7,7⟩ w) &&
  Nat.blt (dot ⟨0,0,5,2,0⟩ w) (dot ⟨7,7,0,0,1⟩ w) &&
  Nat.blt (dot ⟨5,0,0,0,0⟩ w) (dot ⟨0,7,1,1,1⟩ w) &&
  Nat.blt (dot ⟨1,0,0,1,0⟩ w) (dot ⟨0,1,0,0,2⟩ w) &&
  Nat.blt (dot ⟨0,0,0,5,2⟩ w) (dot ⟨1,1,4,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨1,1,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,1,0,0,0⟩ w) (dot ⟨2,0,0,1,2⟩ w) &&
  Nat.blt (dot ⟨1,0,0,1,1⟩ w) (dot ⟨0,1,3,0,0⟩ w) &&
  Nat.blt (dot ⟨5,0,2,0,0⟩ w) (dot ⟨0,7,0,1,4⟩ w) &&
  Nat.blt (dot ⟨0,0,0,5,5⟩ w) (dot ⟨7,1,7,0,0⟩ w) &&
  Nat.blt (dot ⟨1,0,1,1,0⟩ w) (dot ⟨0,3,0,0,1⟩ w) &&
  Nat.blt (dot ⟨3,0,1,2,0⟩ w) (dot ⟨0,3,0,0,7⟩ w)

theorem wallsT31110 (h : gets k T3 ⟨true,true,true,false⟩ w) :
    gateT31110 w = true := by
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
  have h9 : 0<(-b) := by omega
  have h10 : 0<(-c) := by omega
  have h11 : 0≤(c+d) := by omega
  simp only [gateT31110,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨0,0,1,0,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-c)) + 2*((s+a)*(s-c-d)) + (s-d)*(-c) + 3*((s-c-d)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h10)) (Int.mul_pos (by decide) (Int.mul_pos h2 h7))) (Int.mul_pos h5 h10)) (Int.mul_pos (by decide) (Int.mul_pos h7 h10)))
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨0,1,0,0,0⟩
    apply strictOf (g:=1) (y:=(s+b-c-d)*(c+d) + 2*((s+b)*(-c)) + 3*((s+b)*(c+d)) + 2*((s-d)*(s+a+b)) + 2*((s-d)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (Int.le_of_lt h3) h11) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10)))
  · apply passLt paid ⟨1,0,1,1,0⟩ ⟨0,2,0,0,2⟩
    apply strictOf (g:=1) (y:=3*((-b+d)*(s+a+b)) + 3*((s+a)*(s+a)) + 3*((s+b-c-d)*(c+d)) + 3*((s+b)*(c+d)) + 3*((s-d)*(s+a+b)) + 3*((s+a+b)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8)))
  · apply passLt paid ⟨0,0,0,2,1⟩ ⟨1,1,1,0,0⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(-c)) + 2*((-b+d)*(-a)) + 2*((s+b-c-d)*(s+a+b)) + 2*((s+b)*(c+d)) + 2*((s-d)*(-c)) + 4*((s-c-d)*(-c)) + 2*((-a)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h10)) (Int.mul_pos (by decide) (Int.mul_pos h1 h8))) (Int.mul_pos (by decide) (Int.mul_pos h3 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10))) (Int.mul_pos (by decide) (Int.mul_pos h7 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11)))
  · apply passLt paid ⟨0,5,0,0,0⟩ ⟨7,0,1,7,7⟩
    apply strictOf (g:=1) (y:=12*((-b+d)*(-b)) + 12*((s+b)*(-b)) + 6*((s-d)*(s-d)) + 12*((s-d)*(-b)) + 24*((-b)*(c+d)) + 6*((c+d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h9)) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h5))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h9) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h11 h11)))
  · apply passLt paid ⟨0,0,5,2,0⟩ ⟨7,7,0,0,1⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-b+d)) + 6*((-a+c)*(s+a+b)) + 12*((-b+d)*(c+d)) + 12*((s+b)*(c+d)) + 6*((s+a+b)*(s+a+b)) + 12*((s-c-d)*(c+d)) + 6*((-a)*(-c)) + 12*((-a)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos (by decide) (Int.mul_pos h6 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h11))) (Int.mul_pos (by decide) (Int.mul_pos h8 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11)))
  · apply passLt paid ⟨5,0,0,0,0⟩ ⟨0,7,1,1,1⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-a+c)) + 12*((-a+c)*(s+b-c-d)) + 12*((-b+d)*(s+b-c-d)) + 6*((-b+d)*(s+a+b)) + 12*((s+b)*(s+a+b)) + 6*((s-d)*(s+a+b)) + 6*((s+a+b)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8)))
  · apply passLt paid ⟨1,0,0,1,0⟩ ⟨0,1,0,0,2⟩
    apply strictOf (g:=1) (y:=(-a+c)*(s+a+b) + (-b+d)*(s+b-c-d) + 2*((-b+d)*(s+a+b)) + 4*((s+a)*(s+a)) + (s+a)*(s-c-d) + (s+b-c-d)*(c+d) + (s-d)*(s+a+b) + (s-d)*(-c) + 3*((s+a+b)*(-a)) + (-b)*(-c))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos h0 h6) (Int.mul_pos h1 h3)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_pos h2 h7)) (Int.mul_nonneg (Int.le_of_lt h3) h11)) (Int.mul_pos h5 h6)) (Int.mul_pos h5 h10)) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_pos h9 h10))
  · apply passLt paid ⟨0,0,0,5,2⟩ ⟨1,1,4,0,0⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(-c)) + 6*((s+a)*(s+b-c-d)) + 3*((s-d)*(-c)) + 15*((s-c-d)*(-c)) + 6*((-a)*(c+d)) + 3*((-b)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h10)) (Int.mul_pos (by decide) (Int.mul_pos h2 h3))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10))) (Int.mul_pos (by decide) (Int.mul_pos h7 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11))) (Int.mul_pos (by decide) (Int.mul_pos h9 h9)))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨1,1,0,0,1⟩
    apply strictOf (g:=1) (y:=3*((-b+d)*(c+d)) + 2*((s+a)*(s-d)) + 3*((s+b)*(c+d)) + (s-d)*(c+d) + 2*((s-c-d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11)) (Int.mul_pos (by decide) (Int.mul_pos h2 h5))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_nonneg (Int.le_of_lt h5) h11)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h11)))
  · apply passLt paid ⟨0,1,0,0,0⟩ ⟨2,0,0,1,2⟩
    apply strictOf (g:=1) (y:=3*((-b+d)*(-b)) + 2*((-b+d)*(c+d)) + 2*((s+a)*(s-d)) + 3*((s+b)*(-b)) + 3*((s-d)*(-b)) + 4*((-b)*(c+d)) + (c+d)*(c+d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h5))) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h9) h11))) (Int.mul_nonneg h11 h11))
  · apply passLt paid ⟨1,0,0,1,1⟩ ⟨0,1,3,0,0⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(s+b-c-d)) + 4*((s+b-c-d)*(s+b)) + 4*((s-d)*(-c)) + 2*((s-c-d)*(s-c-d)) + 4*((-b)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h3)) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10))) (Int.mul_pos (by decide) (Int.mul_pos h7 h7))) (Int.mul_pos (by decide) (Int.mul_pos h9 h10)))
  · apply passLt paid ⟨5,0,2,0,0⟩ ⟨0,7,0,1,4⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-a+c)) + 12*((-a+c)*(s+a+b)) + 15*((-b+d)*(s+a+b)) + 6*((s+a)*(s+a+b)) + 3*((s+b-c-d)*(s+b)) + 15*((s+b-c-d)*(c+d)) + 3*((s+b)*(s+a+b)) + 3*((s-d)*(s-d)) + 3*((s-d)*(s+a+b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h5))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6)))
  · apply passLt paid ⟨0,0,0,5,5⟩ ⟨7,1,7,0,0⟩
    apply strictOf (g:=1) (y:=24*((-b+d)*(-a)) + 6*((s+b-c-d)*(s+b-c-d)) + 24*((s-d)*(-c)) + 6*((-b)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h8)) (Int.mul_pos (by decide) (Int.mul_pos h3 h3))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10))) (Int.mul_pos (by decide) (Int.mul_pos h9 h9)))
  · apply passLt paid ⟨1,0,1,1,0⟩ ⟨0,3,0,0,1⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(s+a+b)) + 4*((s+b-c-d)*(c+d)) + 2*((s+b)*(s+b)) + 4*((s+b)*(c+d)) + 4*((s-d)*(s+a+b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6)))
  · apply passLt paid ⟨3,0,1,2,0⟩ ⟨0,3,0,0,7⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(s+a+b)) + 10*((-b+d)*(s+a+b)) + 10*((s+a)*(s+a)) + 6*((s+a)*(s-c-d)) + 4*((s+b-c-d)*(c+d)) + 2*((s-d)*(s+a+b)) + 2*((s-d)*(c+d)) + 4*((s+a+b)*(-a)) + 2*((-b)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_pos (by decide) (Int.mul_pos h2 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_pos (by decide) (Int.mul_pos h9 h10)))

def passT31110 (k : Nat) := (orders k).filter gateT31110
theorem countT31110k10 : (passT31110 10).length=15 := by decide +kernel
theorem countT31110k11 : (passT31110 11).length=24 := by decide +kernel
theorem countT31110k13 : (passT31110 13).length=57 := by decide +kernel
theorem countT31110k17 : (passT31110 17).length=201 := by decide +kernel
#print axioms wallsT31110

end Gate66
