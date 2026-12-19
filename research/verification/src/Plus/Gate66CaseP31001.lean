import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP31001 (w : Five) : Bool :=
  Nat.blt (dot ⟨1,0,0,3,0⟩ w) (dot ⟨0,1,0,0,4⟩ w) &&
  Nat.blt (dot ⟨1,3,0,0,0⟩ w) (dot ⟨0,0,4,1,0⟩ w) &&
  Nat.blt (dot ⟨0,1,0,0,0⟩ w) (dot ⟨1,0,0,1,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨1,1,1,0,0⟩ w) &&
  Nat.blt (dot ⟨2,0,0,0,0⟩ w) (dot ⟨0,1,1,1,1⟩ w) &&
  Nat.blt (dot ⟨0,2,0,0,0⟩ w) (dot ⟨0,0,2,1,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,2,0⟩ w) (dot ⟨0,1,0,0,2⟩ w) &&
  Nat.blt (dot ⟨1,0,0,1,0⟩ w) (dot ⟨0,1,0,0,2⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,0⟩ w) (dot ⟨0,0,2,1,0⟩ w) &&
  Nat.blt (dot ⟨0,1,0,0,0⟩ w) (dot ⟨1,0,0,0,2⟩ w) &&
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨1,0,2,0,0⟩ w)

theorem wallsP31001 (h : gets k P3 ⟨true,false,false,true⟩ w) :
    gateP31001 w = true := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := h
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
  have h11 : 0<(-b-c) := by omega
  simp only [gateP31001,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨1,0,0,3,0⟩ ⟨0,1,0,0,4⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s+a+b)) + 2*((-b+d)*(s+a+b)) + 2*((-b+d)*(a+d)) + 4*((s+a)*(a+d)) + 2*((s+a)*(-b-c)) + 2*((s-c)*(a+d)) + 12*((s-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h10))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10)))
  · apply passLt paid ⟨1,3,0,0,0⟩ ⟨0,0,4,1,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s-c-d)) + 4*((-b+d)*(s-c-d)) + 2*((-b+d)*(-b-c)) + 2*((s+a)*(-b-c)) + 2*((s-c)*(-b-c)) + 12*((s+b)*(-b-c)) + 2*((d)*(a+d)) + 2*((d)*(-b-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h7)) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos (by decide) (Int.mul_pos h3 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 (Int.le_of_lt h11))))
  · apply passLt paid ⟨0,1,0,0,0⟩ ⟨1,0,0,1,1⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(-b)) + 2*((s+a)*(-b)) + (s+b)*(-b) + (s-d)*(s-c-d) + (s-d)*(-b-c) + 2*((s+a+b)*(-b)) + (-b)*(d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h8)) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos h4 h8)) (Int.mul_pos h5 h7)) (Int.mul_pos h5 h11)) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_nonneg (Int.le_of_lt h8) h9))
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨1,1,1,0,0⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(d)) + 2*((s-c)*(d)) + (s+b)*(s+a+b) + (s+b)*(a+d) + (s-d)*(d) + 2*((s-c-d)*(d)) + (-b)*(d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h9))) (Int.mul_pos h4 h6)) (Int.mul_nonneg (Int.le_of_lt h4) h10)) (Int.mul_nonneg (Int.le_of_lt h5) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9))) (Int.mul_nonneg (Int.le_of_lt h8) h9))
  · apply passLt paid ⟨2,0,0,0,0⟩ ⟨0,1,1,1,1⟩
    apply strictOf (g:=1) (y:=(-a+c)*(s+a+b) + 4*((-a+c)*(s-c-d)) + 4*((-b+d)*(s+a+b)) + (s+a)*(s+a+b) + 2*((s+a)*(s-c-d)) + (s-c)*(s+a+b) + 2*((s+b)*(s-c-d)) + 2*((a+d)*(-b-c)) + 4*((-b-c)*(-b-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos h0 h6) (Int.mul_pos (by decide) (Int.mul_pos h0 h7))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos h2 h6)) (Int.mul_pos (by decide) (Int.mul_pos h2 h7))) (Int.mul_pos h3 h6)) (Int.mul_pos (by decide) (Int.mul_pos h4 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 (Int.le_of_lt h11)))) (Int.mul_pos (by decide) (Int.mul_pos h11 h11)))
  · apply passLt paid ⟨0,2,0,0,0⟩ ⟨0,0,2,1,0⟩
    apply strictOf (g:=1) (y:=(-a+c)*(s-d) + (-a+c)*(s-c-d) + (-a+c)*(-b) + 2*((-b+d)*(-b-c)) + (s+a)*(-b-c) + (s-c)*(-b-c) + 8*((s+b)*(-b-c)) + 2*((s-c-d)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos h0 h5) (Int.mul_pos h0 h7)) (Int.mul_pos h0 h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos h2 h11)) (Int.mul_pos h3 h11)) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h7 h8)))
  · apply passLt paid ⟨0,0,0,2,0⟩ ⟨0,1,0,0,2⟩
    apply strictOf (g:=1) (y:=(-a+c)*(s+b) + (-a+c)*(s+a+b) + (-a+c)*(d) + 2*((-b+d)*(a+d)) + (s+a)*(a+d) + (s-c)*(a+d) + 8*((s-d)*(a+d)) + 2*((s+a+b)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos h0 h4) (Int.mul_pos h0 h6)) (Int.mul_nonneg (Int.le_of_lt h0) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (Int.le_of_lt h2) h10)) (Int.mul_nonneg (Int.le_of_lt h3) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h9)))
  · apply passLt paid ⟨1,0,0,1,0⟩ ⟨0,1,0,0,2⟩
    apply strictOf (g:=1) (y:=5*((-a+c)*(s+a+b)) + (s+a)*(s+a+b) + 4*((s+a)*(a+d)) + 2*((s+a)*(-b-c)) + (s-c)*(s+a+b) + 2*((s-d)*(a+d)) + 2*((s-c-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_pos h2 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h10))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos h3 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))
  · apply passLt paid ⟨1,1,0,0,0⟩ ⟨0,0,2,1,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s-c-d)) + 3*((-b+d)*(s-c-d)) + (s-c)*(s-c-d) + (s-c)*(-b-c) + 2*((s+b)*(-b-c)) + (s-d)*(s-c-d) + 2*((s+a+b)*(-b-c)) + 2*((d)*(a+d)) + 3*((d)*(-b-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h7)) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_pos h3 h7)) (Int.mul_pos h3 h11)) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos h5 h7)) (Int.mul_pos (by decide) (Int.mul_pos h6 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 (Int.le_of_lt h11))))
  · apply passLt paid ⟨0,1,0,0,0⟩ ⟨1,0,0,0,2⟩
    apply strictOf (g:=3) (y:=7*((-a+c)*(-b)) + 5*((-a+c)*(a+d)) + 2*((-b+d)*(-b)) + 9*((s+a)*(-b)) + 5*((s+a)*(a+d)) + 9*((s+b)*(-b)) + (s+b)*(a+d) + 6*((s-d)*(a+d)) + (s-d)*(-b-c) + 5*((s+a+b)*(-b-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_nonneg (Int.le_of_lt h4) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_pos h5 h11)) (Int.mul_pos (by decide) (Int.mul_pos h6 h11)))
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨1,0,2,0,0⟩
    apply strictOf (g:=3) (y:=7*((-a+c)*(d)) + 5*((-a+c)*(-b-c)) + 2*((-b+d)*(d)) + 9*((s-c)*(d)) + 5*((s-c)*(-b-c)) + (s+b)*(a+d) + 6*((s+b)*(-b-c)) + 9*((s-d)*(d)) + (s-d)*(-b-c) + 5*((s-c-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9)) (Int.mul_pos (by decide) (Int.mul_pos h0 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h9))) (Int.mul_pos (by decide) (Int.mul_pos h3 h11))) (Int.mul_nonneg (Int.le_of_lt h4) h10)) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_pos h5 h11)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))

def passP31001 (k : Nat) := (orders k).filter gateP31001
theorem countP31001k10 : (passP31001 10).length=32 := by decide +kernel
theorem countP31001k11 : (passP31001 11).length=53 := by decide +kernel
theorem countP31001k13 : (passP31001 13).length=117 := by decide +kernel
theorem countP31001k17 : (passP31001 17).length=408 := by decide +kernel
#print axioms wallsP31001

end Gate66
