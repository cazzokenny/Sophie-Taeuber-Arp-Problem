import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP20001 (w : Five) : Bool :=
  Nat.blt (dot ⟨0,0,0,0,1⟩ w) (dot ⟨0,0,0,1,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,1,1⟩ w) (dot ⟨0,1,1,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,5,0,0⟩ w) (dot ⟨7,7,0,1,7⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,1⟩ w) (dot ⟨0,0,1,3,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,5⟩ w) (dot ⟨1,1,1,1,0⟩ w) &&
  Nat.ble (dot ⟨1,0,1,1,1⟩ w) (dot ⟨0,5,0,0,0⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,0⟩ w) (dot ⟨0,0,3,1,1⟩ w) &&
  Nat.blt (dot ⟨0,1,0,0,3⟩ w) (dot ⟨1,0,1,3,0⟩ w) &&
  Nat.blt (dot ⟨7,0,0,4,4⟩ w) (dot ⟨0,8,2,0,0⟩ w) &&
  Nat.blt (dot ⟨5,0,0,0,11⟩ w) (dot ⟨0,7,1,1,0⟩ w)

theorem wallsP20001 (h : gets k P2 ⟨false,false,false,true⟩ w) :
    gateP20001 w = true := by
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
  have h11 : 0<(-a-d) := by omega
  simp only [gateP20001,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨0,0,0,0,1⟩ ⟨0,0,0,1,0⟩
    apply strictOf (g:=1) (y:=(-b+d)*(-a-d) + 2*((s+a)*(b)) + 2*((s+a)*(-a-d)) + (s+b)*(-a-d) + (s-d)*(s-d) + (s-d)*(-a-d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos h1 h11) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos h4 h11)) (Int.mul_pos h5 h5)) (Int.mul_pos h5 h11))
  · apply passLt paid ⟨1,0,0,1,1⟩ ⟨0,1,1,0,0⟩
    apply strictOf (g:=1) (y:=3*((-a+c)*(b)) + 2*((-b+d)*(-b+d)) + 4*((-b+d)*(s-c-d)) + 2*((-b+d)*(b)) + 3*((s+a)*(b)) + 3*((s-c)*(b)) + 2*((s-d)*(b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h1))) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8)))
  · apply passLt paid ⟨0,0,5,0,0⟩ ⟨7,7,0,1,7⟩
    apply strictOf (g:=1) (y:=24*((-b+d)*(c)) + 6*((s+a)*(s+a)) + 24*((s+b)*(c)) + 6*((d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9)) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h10)))
  · apply passLt paid ⟨1,1,0,0,1⟩ ⟨0,0,1,3,0⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s-c-d)) + 4*((s+a)*(-a-d)) + 4*((s-c)*(s-c-d)) + 2*((s-d)*(s-d)) + 4*((c)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h7)) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos (by decide) (Int.mul_pos h3 h7))) (Int.mul_pos (by decide) (Int.mul_pos h5 h5))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 (Int.le_of_lt h11))))
  · apply passLt paid ⟨0,0,0,0,5⟩ ⟨1,1,1,1,0⟩
    apply strictOf (g:=1) (y:=6*((-b+d)*(-a-d)) + 12*((s+a)*(b)) + 6*((s+a)*(-a-d)) + 6*((s+b)*(-a-d)) + 6*((d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h11)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h10)))
  · apply passLe paid hs ⟨1,0,1,1,1⟩ ⟨0,5,0,0,0⟩
    apply weakOf (g:=1) (y:=6*((-b+d)*(b)) + 6*((s+b)*(b)) + 12*((s+b)*(c)) + 6*((s-d)*(b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8)))
  · apply passLt paid ⟨1,1,0,0,0⟩ ⟨0,0,3,1,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s-c-d)) + 4*((-b+d)*(s+a)) + 2*((-b+d)*(s-c-d)) + 6*((s-c)*(s-c)) + 2*((s+a+b)*(s-c-d)) + 4*((s-c-d)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h7)) (Int.mul_pos (by decide) (Int.mul_pos h1 h2))) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_pos (by decide) (Int.mul_pos h3 h3))) (Int.mul_pos (by decide) (Int.mul_pos h6 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9)))
  · apply passLt paid ⟨0,1,0,0,3⟩ ⟨1,0,1,3,0⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(d)) + 8*((-b+d)*(-a-d)) + 6*((s+a)*(-a-d)) + 4*((s+b)*(s-c-d)) + 6*((s-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10)) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h7))) (Int.mul_pos (by decide) (Int.mul_pos h5 h11)))
  · apply passLt paid ⟨7,0,0,4,4⟩ ⟨0,8,2,0,0⟩
    apply strictOf (g:=1) (y:=24*((-a+c)*(b)) + 6*((-b+d)*(s+a+b)) + 6*((-b+d)*(s-c-d)) + 18*((s+a)*(b)) + 12*((s-d)*(b)) + 12*((s-d)*(c)) + 6*((s+a+b)*(b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h8)))
  · apply passLt paid ⟨5,0,0,0,11⟩ ⟨0,7,1,1,0⟩
    apply strictOf (g:=1) (y:=16*((-a+c)*(b)) + 8*((-a+c)*(-a-d)) + 4*((-b+d)*(b)) + 32*((s+a)*(b)) + 20*((s+a)*(-a-d)) + 4*((s+b)*(b)) + 4*((s+b)*(-a-d)) + 4*((s-d)*(c)) + 8*((s+a+b)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_pos (by decide) (Int.mul_pos h0 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h9)))

def passP20001 (k : Nat) := (orders k).filter gateP20001
theorem countP20001k10 : (passP20001 10).length=3 := by decide +kernel
theorem countP20001k11 : (passP20001 11).length=10 := by decide +kernel
theorem countP20001k13 : (passP20001 13).length=22 := by decide +kernel
theorem countP20001k17 : (passP20001 17).length=92 := by decide +kernel
#print axioms wallsP20001

end Gate66
