import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT40100 (w : Five) : Bool :=
  Nat.blt (dot ⟨3,0,1,1,3⟩ w) (dot ⟨0,3,0,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,1,0⟩ w) (dot ⟨0,0,1,0,0⟩ w) &&
  Nat.blt (dot ⟨3,0,1,11,0⟩ w) (dot ⟨0,3,0,0,7⟩ w) &&
  Nat.blt (dot ⟨1,0,0,3,1⟩ w) (dot ⟨0,1,1,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,5,5⟩ w) (dot ⟨7,1,7,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,3,0⟩ w) (dot ⟨1,1,0,0,3⟩ w)

theorem wallsT40100 (h : gets k T4 ⟨false,true,false,false⟩ w) :
    gateT40100 w = true := by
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
  have h9 : 0<(-c) := by omega
  have h10 : 0≤(a+d) := by omega
  have h11 : 0≤(c+d) := by omega
  simp only [gateT40100,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨3,0,1,1,3⟩ ⟨0,3,0,0,0⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s-d)) + 8*((-a+c)*(b)) + 9*((-b+d)*(b)) + 8*((s+a)*(b)) + 4*((s+b-c-d)*(c+d)) + 3*((s+b)*(b)) + (s-d)*(b))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_nonneg (Int.le_of_lt h5) h8))
  · apply passLt paid ⟨0,0,0,1,0⟩ ⟨0,0,1,0,0⟩
    apply strictOf (g:=1) (y:=(-b+d)*(-c) + (s+b)*(-c) + 3*((s-d)*(-c)) + 2*((s-d)*(a+d)) + (s-c-d)*(s-c-d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos h1 h9) (Int.mul_pos h4 h9)) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_pos h7 h7))
  · apply passLt paid ⟨3,0,1,11,0⟩ ⟨0,3,0,0,7⟩
    apply strictOf (g:=1) (y:=18*((-a+c)*(b)) + 4*((-a+c)*(-c)) + 2*((-a+c)*(a+d)) + 2*((-b+d)*(s+a)) + 6*((-b+d)*(s+a+b)) + 2*((-b+d)*(a+d)) + 2*((s+a)*(a+d)) + 8*((s+b)*(a+d)) + 6*((s-d)*(-c)) + 26*((s-d)*(a+d)) + 6*((s+a+b)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_pos (by decide) (Int.mul_pos h0 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h2))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_pos (by decide) (Int.mul_pos h6 h9)))
  · apply passLt paid ⟨1,0,0,3,1⟩ ⟨0,1,1,0,0⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(b)) + 2*((-b+d)*(b)) + (-b+d)*(-c) + 4*((s+a)*(b)) + 3*((s+b)*(-c)) + 5*((s-d)*(-c)) + 4*((s-d)*(a+d)) + 2*((b)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos (Int.add_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_pos h1 h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h8 h11)))
  · apply passLt paid ⟨0,0,0,5,5⟩ ⟨7,1,7,0,0⟩
    apply strictOf (g:=1) (y:=24*((-a+c)*(-b+d)) + 24*((-b+d)*(-c)) + 6*((s+b-c-d)*(s+b-c-d)) + 24*((s-d)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_pos (by decide) (Int.mul_pos h3 h3))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9)))
  · apply passLt paid ⟨0,0,1,3,0⟩ ⟨1,1,0,0,3⟩
    apply strictOf (g:=1) (y:=3*((-a+c)*(-b+d)) + 6*((-a+c)*(b)) + 4*((-b+d)*(s+a)) + 3*((-b+d)*(c+d)) + 3*((s+b)*(a+d)) + 9*((s-d)*(a+d)) + 2*((-c)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8))) (Int.mul_pos (by decide) (Int.mul_pos h1 h2))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h9) h11)))

def passT40100 (k : Nat) := (orders k).filter gateT40100
theorem countT40100k10 : (passT40100 10).length=2 := by decide +kernel
theorem countT40100k11 : (passT40100 11).length=5 := by decide +kernel
theorem countT40100k13 : (passT40100 13).length=13 := by decide +kernel
theorem countT40100k17 : (passT40100 17).length=58 := by decide +kernel
#print axioms wallsT40100

end Gate66
