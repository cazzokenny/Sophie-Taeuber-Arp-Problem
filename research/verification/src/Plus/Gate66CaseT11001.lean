import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT11001 (w : Five) : Bool :=
  Nat.blt (dot ⟨2,0,0,0,1⟩ w) (dot ⟨0,1,0,0,0⟩ w) &&
  Nat.blt (dot ⟨5,5,0,0,0⟩ w) (dot ⟨0,0,7,1,1⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,0⟩ w) (dot ⟨0,0,1,1,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,2⟩ w) (dot ⟨1,1,0,3,0⟩ w) &&
  Nat.blt (dot ⟨3,0,0,1,1⟩ w) (dot ⟨0,1,1,0,0⟩ w)

theorem wallsT11001 (h : gets k T1 ⟨true,false,false,true⟩ w) :
    gateT11001 w = true := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := h
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have h0 : 0<(-a+c) := by omega
  have h1 : 0<(-b+d) := by omega
  have h2 : 0<(s+a) := by omega
  have h4 : 0<(s+b) := by omega
  have h5 : 0<(s-d) := by omega
  have h6 : 0<(s+a+b) := by omega
  have h7 : 0<(s-c-d) := by omega
  have h8 : 0<(-a) := by omega
  have h9 : 0≤(b) := by omega
  have h10 : 0≤(d) := by omega
  have h11 : 0<(-c-d) := by omega
  simp only [gateT11001,Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨2,0,0,0,1⟩ ⟨0,1,0,0,0⟩
    apply strictOf (g:=2) (y:=4*((-a+c)*(s-d)) + 8*((-a+c)*(b)) + 7*((-b+d)*(b)) + 4*((-b+d)*(-c-d)) + 4*((s+a)*(b)) + (s+b)*(b) + 3*((s-d)*(b)) + 4*((s+a+b)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h9))) (Int.mul_nonneg (Int.le_of_lt h4) h9)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h6) h10)))
  · apply passLt paid ⟨5,5,0,0,0⟩ ⟨0,0,7,1,1⟩
    apply strictOf (g:=1) (y:=12*((-b+d)*(s+a)) + 24*((-b+d)*(-c-d)) + 24*((s+b)*(-c-d)) + 6*((d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h2)) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h10)))
  · apply passLt paid ⟨1,1,0,0,0⟩ ⟨0,0,1,1,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s-d)) + 2*((-b+d)*(s+a)) + 4*((-b+d)*(-c-d)) + 4*((s+b)*(-c-d)) + 2*((s-d)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_pos (by decide) (Int.mul_pos h1 h2))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h11)))
  · apply passLt paid ⟨0,0,1,0,2⟩ ⟨1,1,0,3,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-b+d)) + 2*((-a+c)*(s+b)) + 4*((-a+c)*(s-d)) + 2*((-a+c)*(s-c-d)) + 2*((-a+c)*(-a)) + 2*((s+a)*(-a)) + 6*((s+a)*(b)) + 4*((s-d)*(-c-d)) + 2*((-c-d)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_pos (by decide) (Int.mul_pos h0 h5))) (Int.mul_pos (by decide) (Int.mul_pos h0 h7))) (Int.mul_pos (by decide) (Int.mul_pos h0 h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h11))) (Int.mul_pos (by decide) (Int.mul_pos h11 h11)))
  · apply passLt paid ⟨3,0,0,1,1⟩ ⟨0,1,1,0,0⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(s+a+b)) + 2*((-b+d)*(b)) + 8*((-b+d)*(-c-d)) + 2*((s+b)*(b)) + 6*((s-d)*(b)) + 2*((d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h9))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h10)))

def passT11001 (k : Nat) := (orders k).filter gateT11001
theorem countT11001k10 : (passT11001 10).length=0 := by decide +kernel
theorem countT11001k11 : (passT11001 11).length=0 := by decide +kernel
theorem countT11001k13 : (passT11001 13).length=2 := by decide +kernel
theorem countT11001k17 : (passT11001 17).length=15 := by decide +kernel
#print axioms wallsT11001

end Gate66
