import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT20000 (w : Five) : Bool :=
  Nat.blt (dot ⟨3,0,1,1,3⟩ w) (dot ⟨0,3,0,0,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,5,0⟩ w) (dot ⟨0,1,1,0,7⟩ w) &&
  Nat.blt (dot ⟨1,0,0,1,1⟩ w) (dot ⟨0,1,1,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,1,0⟩ w) (dot ⟨1,1,0,0,1⟩ w) &&
  Nat.blt (dot ⟨3,0,1,7,0⟩ w) (dot ⟨0,3,0,0,9⟩ w)

theorem wallsT20000 (h : gets k T2 ⟨false,false,false,false⟩ w) :
    gateT20000 w = true := by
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
  have h8 : 0≤(b) := by omega
  have h9 : 0≤(d) := by omega
  have h10 : 0≤(a+d) := by omega
  have h11 : 0≤(c+d) := by omega
  simp only [gateT20000,Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨3,0,1,1,3⟩ ⟨0,3,0,0,0⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s-d)) + 8*((-a+c)*(b)) + 9*((-b+d)*(b)) + 8*((s+a)*(b)) + 4*((s+b-c-d)*(c+d)) + 3*((s+b)*(b)) + (s-d)*(b))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_nonneg (Int.le_of_lt h5) h8))
  · apply passLt paid ⟨1,0,0,5,0⟩ ⟨0,1,1,0,7⟩
    apply strictOf (g:=1) (y:=6*((-b+d)*(s+a)) + 2*((-b+d)*(s+a+b)) + 4*((-b+d)*(s-c-d)) + 8*((-b+d)*(a+d)) + 24*((s-d)*(a+d)) + 6*((b)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h2)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h8 h9)))
  · apply passLt paid ⟨1,0,0,1,1⟩ ⟨0,1,1,0,0⟩
    apply strictOf (g:=1) (y:=(-b+d)*(s+b-c-d) + (-b+d)*(b) + 3*((s+b-c-d)*(d)) + 5*((s-d)*(b)) + 3*((b)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos h1 h3) (Int.mul_nonneg (Int.le_of_lt h1) h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h8 h11)))
  · apply passLt paid ⟨0,0,1,1,0⟩ ⟨1,1,0,0,1⟩
    apply strictOf (g:=1) (y:=6*((-a+c)*(-b+d)) + 2*((-a+c)*(s+b-c-d)) + 2*((-a+c)*(s+a+b)) + 2*((-a+c)*(b)) + 2*((-b+d)*(a+d)) + 2*((s+a)*(a+d)) + 2*((s+b)*(a+d)) + 4*((s-c-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))
  · apply passLt paid ⟨3,0,1,7,0⟩ ⟨0,3,0,0,9⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(b)) + 6*((-b+d)*(s+a)) + 6*((-b+d)*(s+a+b)) + 8*((-b+d)*(a+d)) + 4*((s+b-c-d)*(c+d)) + 28*((s-d)*(a+d)) + 4*((s+a+b)*(c+d)) + 4*((s-c-d)*(a+d)) + 6*((b)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h2))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h8 h9)))

def passT20000 (k : Nat) := (orders k).filter gateT20000
theorem countT20000k10 : (passT20000 10).length=7 := by decide +kernel
theorem countT20000k11 : (passT20000 11).length=16 := by decide +kernel
theorem countT20000k13 : (passT20000 13).length=38 := by decide +kernel
theorem countT20000k17 : (passT20000 17).length=148 := by decide +kernel
#print axioms wallsT20000

end Gate66
