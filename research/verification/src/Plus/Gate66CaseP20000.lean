import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP20000 (w : Five) : Bool :=
  Nat.blt (dot ⟨13,0,0,7,7⟩ w) (dot ⟨0,11,5,0,0⟩ w) &&
  Nat.blt (dot ⟨3,1,0,0,0⟩ w) (dot ⟨0,0,3,1,1⟩ w) &&
  Nat.ble (dot ⟨0,0,2,2,0⟩ w) (dot ⟨1,4,0,0,4⟩ w) &&
  Nat.blt (dot ⟨2,0,0,5,0⟩ w) (dot ⟨0,1,1,0,7⟩ w) &&
  Nat.blt (dot ⟨5,0,0,2,5⟩ w) (dot ⟨0,7,1,0,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,1,1⟩ w) (dot ⟨0,1,1,0,0⟩ w) &&
  Nat.blt (dot ⟨17,5,0,0,0⟩ w) (dot ⟨0,0,13,7,7⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨1,1,0,1,1⟩ w) &&
  Nat.ble (dot ⟨1,0,1,1,1⟩ w) (dot ⟨0,5,0,0,0⟩ w) &&
  Nat.blt (dot ⟨7,1,0,1,0⟩ w) (dot ⟨0,0,5,0,5⟩ w) &&
  Nat.blt (dot ⟨2,0,0,2,0⟩ w) (dot ⟨0,1,1,0,1⟩ w)

theorem wallsP20000 (h : gets k P2 ⟨false,false,false,false⟩ w) :
    gateP20000 w = true := by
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
  have h8 : 0≤(b) := by omega
  have h9 : 0≤(c) := by omega
  have h10 : 0≤(d) := by omega
  have h11 : 0≤(a+d) := by omega
  simp only [gateP20000,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨13,0,0,7,7⟩ ⟨0,11,5,0,0⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(s-c-d)) + 48*((-a+c)*(b)) + 36*((s+a)*(b)) + 12*((s-c)*(a+d)) + 12*((s-c-d)*(d)) + 12*((c)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h7)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 h9)))
  · apply passLt paid ⟨3,1,0,0,0⟩ ⟨0,0,3,1,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s-c-d)) + 10*((-b+d)*(s-c-d)) + 8*((-b+d)*(a+d)) + 2*((s-c)*(s-c)) + 4*((s+b)*(s-c-d)) + 2*((s+a+b)*(s-c-d)) + 4*((b)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h7)) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_pos (by decide) (Int.mul_pos h3 h3))) (Int.mul_pos (by decide) (Int.mul_pos h4 h7))) (Int.mul_pos (by decide) (Int.mul_pos h6 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h8 h10)))
  · apply passLe paid hs ⟨0,0,2,2,0⟩ ⟨1,4,0,0,4⟩
    apply weakOf (g:=2) (y:=12*((-a+c)*(b)) + 3*((-a+c)*(a+d)) + 18*((-b+d)*(c)) + 6*((s+a)*(c)) + 3*((s+a)*(a+d)) + 9*((s-c)*(a+d)) + 18*((s+b)*(c)) + 12*((s-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11)))
  · apply passLt paid ⟨2,0,0,5,0⟩ ⟨0,1,1,0,7⟩
    apply strictOf (g:=1) (y:=6*((-b+d)*(s+a+b)) + 6*((-b+d)*(s-c-d)) + 12*((-b+d)*(a+d)) + 24*((s-d)*(a+d)) + 6*((b)*(b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h8 h8)))
  · apply passLt paid ⟨5,0,0,2,5⟩ ⟨0,7,1,0,0⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(s-d)) + 24*((-a+c)*(b)) + 24*((s+a)*(b)) + 6*((s-d)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9)))
  · apply passLt paid ⟨1,0,0,1,1⟩ ⟨0,1,1,0,0⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(-b+d)) + 4*((-b+d)*(s-c-d)) + 5*((-b+d)*(b)) + 3*((s+b)*(b)) + 5*((s-d)*(b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h1)) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8)))
  · apply passLt paid ⟨17,5,0,0,0⟩ ⟨0,0,13,7,7⟩
    apply strictOf (g:=1) (y:=60*((-b+d)*(s-c-d)) + 48*((-b+d)*(a+d)) + 36*((s+b)*(s-c-d)) + 6*((s-d)*(s-d)) + 24*((b)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h7)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h7))) (Int.mul_pos (by decide) (Int.mul_pos h5 h5))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h8 h10)))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨1,1,0,1,1⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(c)) + 4*((s+b)*(c)) + 2*((s-d)*(s-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h5)))
  · apply passLe paid hs ⟨1,0,1,1,1⟩ ⟨0,5,0,0,0⟩
    apply weakOf (g:=1) (y:=6*((-b+d)*(b)) + 6*((s+b)*(b)) + 12*((s+b)*(c)) + 6*((s-d)*(b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8)))
  · apply passLt paid ⟨7,1,0,1,0⟩ ⟨0,0,5,0,5⟩
    apply strictOf (g:=1) (y:=24*((-b+d)*(s-c-d)) + 24*((-b+d)*(a+d)) + 12*((s+b)*(s-c-d)) + 12*((s-d)*(a+d)) + 12*((b)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h7)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h8 h10)))
  · apply passLt paid ⟨2,0,0,2,0⟩ ⟨0,1,1,0,1⟩
    apply strictOf (g:=2) (y:=6*((-a+c)*(b)) + 3*((-a+c)*(a+d)) + 12*((-b+d)*(s-c-d)) + 6*((-b+d)*(a+d)) + 3*((s+a)*(a+d)) + 6*((s-c)*(b)) + 3*((s-c)*(a+d)) + 6*((s-d)*(b)) + 6*((s-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h11))) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11)))

def passP20000 (k : Nat) := (orders k).filter gateP20000
theorem countP20000k10 : (passP20000 10).length=10 := by decide +kernel
theorem countP20000k11 : (passP20000 11).length=17 := by decide +kernel
theorem countP20000k13 : (passP20000 13).length=39 := by decide +kernel
theorem countP20000k17 : (passP20000 17).length=144 := by decide +kernel
#print axioms wallsP20000

end Gate66
