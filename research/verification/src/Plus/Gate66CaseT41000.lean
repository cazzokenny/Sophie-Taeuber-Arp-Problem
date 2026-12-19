import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT41000 (w : Five) : Bool :=
  Nat.blt (dot ⟨1,0,3,7,0⟩ w) (dot ⟨0,1,0,0,11⟩ w) &&
  Nat.blt (dot ⟨3,0,0,0,1⟩ w) (dot ⟨0,4,2,1,0⟩ w) &&
  Nat.blt (dot ⟨1,0,9,0,0⟩ w) (dot ⟨0,1,0,13,3⟩ w) &&
  Nat.blt (dot ⟨0,1,1,0,0⟩ w) (dot ⟨1,0,0,2,2⟩ w) &&
  Nat.blt (dot ⟨1,0,1,3,0⟩ w) (dot ⟨0,3,0,0,3⟩ w) &&
  Nat.blt (dot ⟨1,0,0,0,0⟩ w) (dot ⟨0,1,0,1,0⟩ w) &&
  Nat.blt (dot ⟨0,0,5,0,0⟩ w) (dot ⟨1,1,0,7,1⟩ w) &&
  Nat.blt (dot ⟨0,1,0,0,0⟩ w) (dot ⟨1,0,1,1,1⟩ w) &&
  Nat.blt (dot ⟨0,0,1,1,0⟩ w) (dot ⟨1,1,0,0,1⟩ w) &&
  Nat.blt (dot ⟨1,0,0,0,1⟩ w) (dot ⟨0,3,1,1,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,0,1⟩ w) (dot ⟨0,1,3,3,0⟩ w) &&
  Nat.blt (dot ⟨1,0,1,5,0⟩ w) (dot ⟨0,1,0,0,7⟩ w) &&
  Nat.blt (dot ⟨0,0,7,0,1⟩ w) (dot ⟨11,11,0,5,0⟩ w) &&
  Nat.blt (dot ⟨0,1,1,1,0⟩ w) (dot ⟨1,0,0,0,5⟩ w) &&
  Nat.blt (dot ⟨1,0,3,0,0⟩ w) (dot ⟨0,1,0,1,3⟩ w)

theorem wallsT41000 (h : gets k T4 ⟨true,false,false,false⟩ w) :
    gateT41000 w = true := by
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
  have h9 : 0≤(c) := by omega
  have h10 : 0≤(a+d) := by omega
  have h11 : 0≤(c+d) := by omega
  simp only [gateT41000,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨1,0,3,7,0⟩ ⟨0,1,0,0,11⟩
    apply strictOf (g:=1) (y:=8*((-b+d)*(s+a+b)) + 4*((-b+d)*(c)) + 14*((-b+d)*(a+d)) + 2*((s+b)*(a+d)) + 34*((s-d)*(a+d)) + 4*((s+a+b)*(-b)) + 8*((s-c-d)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_pos (by decide) (Int.mul_pos h7 h8)))
  · apply passLt paid ⟨3,0,0,0,1⟩ ⟨0,4,2,1,0⟩
    apply strictOf (g:=1) (y:=7*((-a+c)*(s+b-c-d)) + 2*((-a+c)*(s+a+b)) + 6*((-a+c)*(c)) + 9*((-b+d)*(s+b-c-d)) + 2*((-b+d)*(c)) + 3*((s+a)*(s+b-c-d)) + 2*((s+b-c-d)*(s+b)) + 2*((s+b-c-d)*(s-d)) + 3*((s+b)*(s+b)) + 2*((s+b)*(s+a+b)) + 2*((a+d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_pos (by decide) (Int.mul_pos h2 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_pos (by decide) (Int.mul_pos h3 h5))) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h10)))
  · apply passLt paid ⟨1,0,9,0,0⟩ ⟨0,1,0,13,3⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(s-d)) + 8*((-a+c)*(s+a+b)) + 8*((-a+c)*(c)) + 8*((-b+d)*(c)) + 4*((s+b-c-d)*(-b)) + 4*((s-d)*(c)) + 40*((s-c-d)*(c)) + 8*((a+d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_pos (by decide) (Int.mul_pos h3 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h10)))
  · apply passLt paid ⟨0,1,1,0,0⟩ ⟨1,0,0,2,2⟩
    apply strictOf (g:=2) (y:=7*((-b+d)*(-b)) + 8*((-b+d)*(c)) + 4*((-b+d)*(a+d)) + 9*((s+b)*(-b)) + 3*((s-d)*(-b)) + 6*((s-d)*(c)) + 6*((s-c-d)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9)))
  · apply passLt paid ⟨1,0,1,3,0⟩ ⟨0,3,0,0,3⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+b-c-d)) + 2*((-b+d)*(s+b-c-d)) + 4*((-b+d)*(s+a+b)) + 4*((-b+d)*(a+d)) + 2*((s+a)*(s+b-c-d)) + 2*((s+b)*(s+b)) + 4*((s+b)*(c+d)) + 12*((s-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_pos (by decide) (Int.mul_pos h2 h3))) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10)))
  · apply passLt paid ⟨1,0,0,0,0⟩ ⟨0,1,0,1,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+b-c-d)) + (-a+c)*(s+a+b) + 3*((-a+c)*(c)) + 3*((-b+d)*(s+b-c-d)) + (-b+d)*(c) + (s+b-c-d)*(s+b) + (s+b-c-d)*(s-d) + (s+b)*(s+a+b) + 3*((s-c-d)*(c)) + (a+d)*(a+d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_pos h0 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_nonneg (Int.le_of_lt h1) h9)) (Int.mul_pos h3 h4)) (Int.mul_pos h3 h5)) (Int.mul_pos h4 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9))) (Int.mul_nonneg h10 h10))
  · apply passLt paid ⟨0,0,5,0,0⟩ ⟨1,1,0,7,1⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(s-d)) + 24*((s-c-d)*(c)) + 6*((c+d)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h11 h11)))
  · apply passLt paid ⟨0,1,0,0,0⟩ ⟨1,0,1,1,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-b)) + 2*((-b+d)*(-b)) + 2*((s+a)*(-b)) + 2*((s+b)*(-b)) + 2*((s-c-d)*(s-c-d)) + 2*((-b)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h8)) (Int.mul_pos (by decide) (Int.mul_pos h1 h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_pos (by decide) (Int.mul_pos h7 h7))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h11)))
  · apply passLt paid ⟨0,0,1,1,0⟩ ⟨1,1,0,0,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-a+c)) + 4*((-a+c)*(-b+d)) + 4*((-a+c)*(s+b-c-d)) + 4*((-a+c)*(a+d)) + 2*((-b+d)*(a+d)) + 2*((s+a)*(a+d)) + 2*((s+b)*(a+d)) + 4*((s-c-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h1))) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))
  · apply passLt paid ⟨1,0,0,0,1⟩ ⟨0,3,1,1,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+b-c-d)) + 4*((-a+c)*(s-d)) + 4*((-b+d)*(s+b-c-d)) + 2*((s+a)*(s+b-c-d)) + 2*((s+b-c-d)*(s-d)) + 4*((s+b)*(s+b)) + 2*((s+b)*(c+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_pos (by decide) (Int.mul_pos h0 h5))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h2 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h5))) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11)))
  · apply passLt paid ⟨1,0,0,0,1⟩ ⟨0,1,3,3,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+b-c-d)) + 8*((-a+c)*(s-d)) + 2*((-b+d)*(s+b-c-d)) + 2*((s+a)*(s+b-c-d)) + 2*((s+b-c-d)*(s+b)) + 2*((s+b-c-d)*(c+d)) + 6*((s-c-d)*(s-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_pos (by decide) (Int.mul_pos h0 h5))) (Int.mul_pos (by decide) (Int.mul_pos h1 h3))) (Int.mul_pos (by decide) (Int.mul_pos h2 h3))) (Int.mul_pos (by decide) (Int.mul_pos h3 h4))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h7 h7)))
  · apply passLt paid ⟨1,0,1,5,0⟩ ⟨0,1,0,0,7⟩
    apply strictOf (g:=1) (y:=8*((-b+d)*(s+a+b)) + 8*((-b+d)*(a+d)) + 24*((s-d)*(a+d)) + 2*((s-c-d)*(s-c-d)) + 4*((s-c-d)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_pos (by decide) (Int.mul_pos h7 h7))) (Int.mul_pos (by decide) (Int.mul_pos h7 h8)))
  · apply passLt paid ⟨0,0,7,0,1⟩ ⟨11,11,0,5,0⟩
    apply strictOf (g:=1) (y:=24*((-a+c)*(-b+d)) + 12*((-a+c)*(s-d)) + 24*((-b+d)*(c+d)) + 24*((s+b-c-d)*(c)) + 18*((s+b-c-d)*(c+d)) + 12*((s+b)*(s+b)) + 6*((s+b)*(c+d)) + 12*((c)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h5))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 h9)))
  · apply passLt paid ⟨0,1,1,1,0⟩ ⟨1,0,0,0,5⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(-b)) + 4*((-b+d)*(c)) + 5*((-b+d)*(a+d)) + 6*((s+a)*(-b)) + 6*((s+b)*(-b)) + 3*((s+b)*(a+d)) + 9*((s-d)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h8)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10)))
  · apply passLt paid ⟨1,0,3,0,0⟩ ⟨0,1,0,1,3⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(s+a+b)) + 2*((-b+d)*(c)) + 2*((s+b)*(c)) + 2*((s-d)*(c)) + 4*((s+a+b)*(c+d)) + 8*((s-c-d)*(c)) + 4*((s-c-d)*(a+d)) + 4*((-b)*(a+d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h10)))

def passT41000 (k : Nat) := (orders k).filter gateT41000
theorem countT41000k10 : (passT41000 10).length=26 := by decide +kernel
theorem countT41000k11 : (passT41000 11).length=46 := by decide +kernel
theorem countT41000k13 : (passT41000 13).length=106 := by decide +kernel
theorem countT41000k17 : (passT41000 17).length=337 := by decide +kernel
#print axioms wallsT41000

end Gate66
