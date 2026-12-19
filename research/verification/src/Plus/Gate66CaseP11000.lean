import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP11000 (w : Five) : Bool :=
  Nat.blt (dot ⟨1,0,0,1,1⟩ w) (dot ⟨0,1,1,0,0⟩ w) &&
  Nat.ble (dot ⟨1,0,1,1,1⟩ w) (dot ⟨0,5,0,0,0⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,0⟩ w) (dot ⟨0,0,3,1,1⟩ w) &&
  Nat.blt (dot ⟨7,0,0,4,4⟩ w) (dot ⟨0,8,2,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨1,1,0,1,1⟩ w) &&
  Nat.blt (dot ⟨5,0,0,0,5⟩ w) (dot ⟨0,7,1,1,0⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,0⟩ w) (dot ⟨0,0,1,3,3⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,11⟩ w) (dot ⟨13,1,7,19,0⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,1⟩ w) (dot ⟨0,0,5,5,0⟩ w) &&
  Nat.blt (dot ⟨0,0,5,0,0⟩ w) (dot ⟨7,7,0,1,7⟩ w)

theorem wallsP11000 (h : gets k P1 ⟨true,false,false,false⟩ w) :
    gateP11000 w = true := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := h
  have hs := (heightBounds cell).1
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have h0 : 0<(-a+c) := by omega
  have h1 : 0<(-b+d) := by omega
  have h2 : 0<(s+a) := by omega
  have h3 : 0<(s-c) := by omega
  have h4 : 0<(s+b) := by omega
  have h5 : 0<(s-d) := by omega
  have h6 : 0<(s+a+b) := by omega
  have h7 : 0<(s-c-d) := by omega
  have h8 : 0<(-a) := by omega
  have h9 : 0≤(b) := by omega
  have h10 : 0≤(c) := by omega
  have h11 : 0≤(d) := by omega
  simp only [gateP11000,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨1,0,0,1,1⟩ ⟨0,1,1,0,0⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(-b+d)) + 4*((-b+d)*(s-c-d)) + 5*((-b+d)*(b)) + 3*((s+b)*(b)) + 5*((s-d)*(b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h1)) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9)))
  · apply passLe paid hs ⟨1,0,1,1,1⟩ ⟨0,5,0,0,0⟩
    apply weakOf (g:=1) (y:=6*((-b+d)*(b)) + 6*((s+b)*(b)) + 12*((s+b)*(c)) + 6*((s-d)*(b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9)))
  · apply passLt paid ⟨1,1,0,0,0⟩ ⟨0,0,3,1,1⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(s+a)) + 2*((-b+d)*(s-c-d)) + 6*((s-c)*(s-c)) + 2*((s+b)*(s-c-d)) + 6*((s-c-d)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h2)) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_pos (by decide) (Int.mul_pos h3 h3))) (Int.mul_pos (by decide) (Int.mul_pos h4 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))
  · apply passLt paid ⟨7,0,0,4,4⟩ ⟨0,8,2,0,0⟩
    apply strictOf (g:=1) (y:=6*((-b+d)*(s+a+b)) + 6*((-b+d)*(s-c-d)) + 9*((-b+d)*(b)) + 15*((s+b)*(b)) + 21*((s-d)*(b)) + 12*((s-d)*(c)) + 24*((b)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 h10)))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨1,1,0,1,1⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(c)) + 4*((s+b)*(c)) + 2*((s-d)*(s-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_pos (by decide) (Int.mul_pos h5 h5)))
  · apply passLt paid ⟨5,0,0,0,5⟩ ⟨0,7,1,1,0⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(s-d)) + 24*((-a+c)*(b)) + 24*((s+a)*(b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h9)))
  · apply passLt paid ⟨1,1,0,0,0⟩ ⟨0,0,1,3,3⟩
    apply strictOf (g:=1) (y:=8*((-b+d)*(s+a)) + 4*((-b+d)*(s-c-d)) + 4*((s+b)*(s-c-d)) + 6*((s-d)*(s-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h2)) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_pos (by decide) (Int.mul_pos h4 h7))) (Int.mul_pos (by decide) (Int.mul_pos h5 h5)))
  · apply passLt paid ⟨0,0,0,0,11⟩ ⟨13,1,7,19,0⟩
    apply strictOf (g:=1) (y:=48*((-b+d)*(-a)) + 24*((s-c)*(b)) + 12*((s-d)*(s-c-d)) + 60*((s-d)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h7))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8)))
  · apply passLt paid ⟨1,1,0,0,1⟩ ⟨0,0,5,5,0⟩
    apply strictOf (g:=1) (y:=12*((s-c)*(s-c)) + 12*((s-d)*(-a)) + 12*((s-c-d)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h3 h3)) (Int.mul_pos (by decide) (Int.mul_pos h5 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))
  · apply passLt paid ⟨0,0,5,0,0⟩ ⟨7,7,0,1,7⟩
    apply strictOf (g:=1) (y:=24*((-b+d)*(c)) + 12*((s+a)*(s-d)) + 24*((s+b)*(c)) + 6*((d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10)) (Int.mul_pos (by decide) (Int.mul_pos h2 h5))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h11 h11)))

def passP11000 (k : Nat) := (orders k).filter gateP11000
theorem countP11000k10 : (passP11000 10).length=12 := by decide +kernel
theorem countP11000k11 : (passP11000 11).length=33 := by decide +kernel
theorem countP11000k13 : (passP11000 13).length=70 := by decide +kernel
theorem countP11000k17 : (passP11000 17).length=263 := by decide +kernel
#print axioms wallsP11000

end Gate66
