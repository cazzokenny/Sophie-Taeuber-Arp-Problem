import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP31000 (w : Five) : Bool :=
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨0,1,0,0,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,1,0⟩ w) (dot ⟨0,0,1,0,2⟩ w) &&
  Nat.blt (dot ⟨0,1,0,0,0⟩ w) (dot ⟨1,0,0,1,1⟩ w) &&
  Nat.blt (dot ⟨3,0,0,0,0⟩ w) (dot ⟨0,1,2,3,0⟩ w) &&
  Nat.ble (dot ⟨0,0,0,2,0⟩ w) (dot ⟨1,1,1,0,1⟩ w) &&
  Nat.blt (dot ⟨2,0,0,5,0⟩ w) (dot ⟨0,1,1,0,7⟩ w) &&
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨1,1,1,0,0⟩ w) &&
  Nat.blt (dot ⟨2,0,0,0,0⟩ w) (dot ⟨0,0,2,1,1⟩ w) &&
  Nat.blt (dot ⟨0,1,1,1,0⟩ w) (dot ⟨2,0,0,0,5⟩ w)

theorem wallsP31000 (h : gets k P3 ⟨true,false,false,false⟩ w) :
    gateP31000 w = true := by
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
  have h8 : 0<(-b) := by omega
  have h9 : 0≤(d) := by omega
  have h10 : 0≤(a+d) := by omega
  have h11 : 0≤(b+c) := by omega
  simp only [gateP31000,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨0,1,0,0,0⟩
    apply strictOf (g:=1) (y:=(-b+d)*(b+c) + 3*((s-c)*(b+c)) + 2*((s+b)*(b+c)) + (s-d)*(b+c) + (s-c-d)*(s-c-d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt h1) h11) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_nonneg (Int.le_of_lt h5) h11)) (Int.mul_pos h7 h7))
  · apply passLt paid ⟨1,0,0,1,0⟩ ⟨0,0,1,0,2⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(s-c-d)) + 5*((-b+d)*(a+d)) + (s-c)*(s-c-d) + (s+b)*(a+d) + 5*((s-d)*(a+d)) + 2*((s+a+b)*(-b)) + (s-c-d)*(d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h7)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_pos h3 h7)) (Int.mul_nonneg (Int.le_of_lt h4) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_nonneg (Int.le_of_lt h7) h9))
  · apply passLt paid ⟨0,1,0,0,0⟩ ⟨1,0,0,1,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-b)) + (-b+d)*(-b) + 2*((s+a)*(-b)) + 3*((s+b)*(-b)) + (s-d)*(-b) + (s-c-d)*(s-c-d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h8)) (Int.mul_pos h1 h8)) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_pos h5 h8)) (Int.mul_pos h7 h7))
  · apply passLt paid ⟨3,0,0,0,0⟩ ⟨0,1,2,3,0⟩
    apply strictOf (g:=1) (y:=11*((-a+c)*(s-c-d)) + 6*((-a+c)*(b+c)) + 2*((-b+d)*(s-c-d)) + 5*((s+a)*(s-c-d)) + 5*((s-c)*(s-c-d)) + 2*((s-d)*(b+c)) + 6*((d)*(a+d)) + (b+c)*(b+c))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h7)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h11))) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_pos (by decide) (Int.mul_pos h2 h7))) (Int.mul_pos (by decide) (Int.mul_pos h3 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 h10))) (Int.mul_nonneg h11 h11))
  · apply passLe paid hs ⟨0,0,0,2,0⟩ ⟨1,1,1,0,1⟩
    apply weakOf (g:=1) (y:=3*((-a+c)*(d)) + 3*((s+a)*(d)) + 3*((s-c)*(d)) + 6*((s-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10)))
  · apply passLt paid ⟨2,0,0,5,0⟩ ⟨0,1,1,0,7⟩
    apply strictOf (g:=1) (y:=6*((-b+d)*(s+a+b)) + 6*((-b+d)*(s-c-d)) + 12*((-b+d)*(a+d)) + 24*((s-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10)))
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨1,1,1,0,0⟩
    apply strictOf (g:=4) (y:=13*((-a+c)*(d)) + (-b+d)*(d) + 10*((s-c)*(d)) + (s+b)*(s+a+b) + 3*((s+b)*(s-c-d)) + 4*((s+b)*(a+d)) + 10*((s-d)*(d)) + 3*((s+a+b)*(b+c)) + 3*((s-c-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9)) (Int.mul_nonneg (Int.le_of_lt h1) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h9))) (Int.mul_pos h4 h6)) (Int.mul_pos (by decide) (Int.mul_pos h4 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))
  · apply passLt paid ⟨2,0,0,0,0⟩ ⟨0,0,2,1,1⟩
    apply strictOf (g:=1) (y:=(-a+c)*(s-c-d) + 8*((-b+d)*(s-c-d)) + 5*((-b+d)*(a+d)) + (s+a)*(s-c-d) + 3*((s-c)*(s-c-d)) + (s-d)*(s-c-d) + 3*((s-d)*(b+c)) + (s+a+b)*(-b) + (d)*(a+d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos h0 h7) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_pos h2 h7)) (Int.mul_pos (by decide) (Int.mul_pos h3 h7))) (Int.mul_pos h5 h7)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h11))) (Int.mul_pos h6 h8)) (Int.mul_nonneg h9 h10))
  · apply passLt paid ⟨0,1,1,1,0⟩ ⟨2,0,0,0,5⟩
    apply strictOf (g:=1) (y:=3*((-a+c)*(a+d)) + 6*((-b+d)*(-b)) + 6*((-b+d)*(b+c)) + 6*((s+a)*(-b)) + 3*((s+a)*(a+d)) + 3*((s-c)*(a+d)) + 6*((s+b)*(-b)) + 6*((s-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10)) (Int.mul_pos (by decide) (Int.mul_pos h1 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10)))

def passP31000 (k : Nat) := (orders k).filter gateP31000
theorem countP31000k10 : (passP31000 10).length=16 := by decide +kernel
theorem countP31000k11 : (passP31000 11).length=26 := by decide +kernel
theorem countP31000k13 : (passP31000 13).length=61 := by decide +kernel
theorem countP31000k17 : (passP31000 17).length=224 := by decide +kernel
#print axioms wallsP31000

end Gate66
