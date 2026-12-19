import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT50000 (w : Five) : Bool :=
  Nat.ble (dot ⟨2,2,1,0,0⟩ w) (dot ⟨0,0,0,0,2⟩ w) &&
  Nat.blt (dot ⟨2,0,0,0,0⟩ w) (dot ⟨0,2,1,0,0⟩ w) &&
  Nat.ble (dot ⟨0,0,1,2,0⟩ w) (dot ⟨0,0,0,0,2⟩ w) &&
  Nat.blt (dot ⟨0,0,5,0,0⟩ w) (dot ⟨1,1,0,7,1⟩ w) &&
  Nat.blt (dot ⟨4,0,0,0,0⟩ w) (dot ⟨0,2,2,1,0⟩ w) &&
  Nat.blt (dot ⟨0,0,5,0,0⟩ w) (dot ⟨7,7,0,1,1⟩ w) &&
  Nat.blt (dot ⟨1,1,1,0,0⟩ w) (dot ⟨0,0,0,1,1⟩ w)

theorem wallsT50000 (h : gets k T5 ⟨false,false,false,false⟩ w) :
    gateT50000 w = true := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := h
  have hs := (heightBounds cell).1
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have h0 : 0<(-a+c) := by omega
  have h1 : 0<(-b+d) := by omega
  have h2 : 0<(s+a) := by omega
  have h3 : 0<(s+b-c-d) := by omega
  have h4 : 0<(s+b) := by omega
  have h5 : 0<(s-d) := by omega
  have h7 : 0<(s-c-d) := by omega
  have h8 : 0≤(a) := by omega
  have h9 : 0≤(c) := by omega
  have h10 : 0≤(a+d) := by omega
  have h11 : 0≤(c+d) := by omega
  simp only [gateT50000,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLe paid hs ⟨2,2,1,0,0⟩ ⟨0,0,0,0,2⟩
    apply weakOf (g:=1) (y:=7*((-b+d)*(a)) + 7*((s+b)*(a)) + 3*((s-d)*(a)) + 2*((s-c-d)*(a+d)) + 2*((a)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h8 h11)))
  · apply passLt paid ⟨2,0,0,0,0⟩ ⟨0,2,1,0,0⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s+b)) + 7*((-b+d)*(s+b-c-d)) + 2*((-b+d)*(a)) + 2*((-b+d)*(a+d)) + 3*((s+b-c-d)*(s+b)) + (s+b-c-d)*(s-d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h4)) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos h3 h5))
  · apply passLe paid hs ⟨0,0,1,2,0⟩ ⟨0,0,0,0,2⟩
    apply weakOf (g:=1) (y:=2*((-a+c)*(a+d)) + 2*((-b+d)*(a)) + 2*((-b+d)*(a+d)) + 2*((s+a)*(a+d)) + 2*((s+b-c-d)*(a)) + 2*((s+b)*(a+d)) + 6*((s-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10)))
  · apply passLt paid ⟨0,0,5,0,0⟩ ⟨1,1,0,7,1⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(s-d)) + 24*((s-c-d)*(c)) + 6*((c+d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h11 h11)))
  · apply passLt paid ⟨4,0,0,0,0⟩ ⟨0,2,2,1,0⟩
    apply strictOf (g:=1) (y:=8*((-a+c)*(s+b-c-d)) + 6*((-a+c)*(c)) + 9*((-b+d)*(s+b-c-d)) + 4*((-b+d)*(a)) + 3*((s+b-c-d)*(s+b)) + (s+b-c-d)*(s-d) + 2*((s+b-c-d)*(s-c-d)) + (s-c-d)*(s-c-d) + 2*((s-c-d)*(a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos h3 h5)) (Int.mul_pos (by decide) (Int.mul_pos h3 h7))) (Int.mul_pos h7 h7)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h8)))
  · apply passLt paid ⟨0,0,5,0,0⟩ ⟨7,7,0,1,1⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(-b+d)) + 12*((-a+c)*(s+b)) + 24*((-b+d)*(c+d)) + 24*((s+b-c-d)*(c+d)) + 6*((c)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 h9)))
  · apply passLt paid ⟨1,1,1,0,0⟩ ⟨0,0,0,1,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-a+c)) + 4*((-a+c)*(s-c-d)) + 2*((-a+c)*(a)) + 4*((-b+d)*(a)) + 4*((s+b)*(a)) + 2*((s-d)*(a)) + 2*((s-c-d)*(a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h8)))

def passT50000 (k : Nat) := (orders k).filter gateT50000
theorem countT50000k10 : (passT50000 10).length=7 := by decide +kernel
theorem countT50000k11 : (passT50000 11).length=13 := by decide +kernel
theorem countT50000k13 : (passT50000 13).length=33 := by decide +kernel
theorem countT50000k17 : (passT50000 17).length=111 := by decide +kernel
#print axioms wallsT50000

end Gate66
