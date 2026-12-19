import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT20011 (w : Five) : Bool :=
  Nat.blt (dot ⟨2,0,0,0,2⟩ w) (dot ⟨0,1,0,0,0⟩ w) &&
  Nat.blt (dot ⟨5,5,0,0,0⟩ w) (dot ⟨0,0,7,1,1⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,1⟩ w) (dot ⟨0,0,1,1,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,3⟩ w) (dot ⟨1,1,0,3,0⟩ w) &&
  Nat.blt (dot ⟨3,0,0,1,1⟩ w) (dot ⟨0,1,1,0,0⟩ w)

theorem wallsT20011 (h : gets k T2 ⟨false,false,true,true⟩ w) :
    gateT20011 w = true := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := h
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have h0 : 0<(-a+c) := by omega
  have h1 : 0<(-b+d) := by omega
  have h2 : 0<(s+a) := by omega
  have h4 : 0<(s+b) := by omega
  have h5 : 0<(s-d) := by omega
  have h6 : 0<(s+a+b) := by omega
  have h8 : 0≤(b) := by omega
  have h9 : 0≤(d) := by omega
  have h10 : 0<(-a-d) := by omega
  have h11 : 0<(-c-d) := by omega
  simp only [gateT20011,Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨2,0,0,0,2⟩ ⟨0,1,0,0,0⟩
    apply strictOf (g:=2) (y:=4*((-a+c)*(s-d)) + 8*((-a+c)*(b)) + 9*((-b+d)*(b)) + 4*((-b+d)*(-c-d)) + 8*((s+a)*(b)) + 4*((s+a)*(-a-d)) + 3*((s+b)*(b)) + (s-d)*(b))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_nonneg (Int.le_of_lt h5) h8))
  · apply passLt paid ⟨5,5,0,0,0⟩ ⟨0,0,7,1,1⟩
    apply strictOf (g:=1) (y:=12*((-b+d)*(s+a)) + 24*((-b+d)*(-c-d)) + 24*((s+b)*(-c-d)) + 6*((d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h2)) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 h9)))
  · apply passLt paid ⟨1,1,0,0,1⟩ ⟨0,0,1,1,0⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(-c-d)) + 2*((s+a)*(-a-d)) + 4*((s+b)*(-c-d)) + 2*((s-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h11)) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10)))
  · apply passLt paid ⟨0,0,1,0,3⟩ ⟨1,1,0,3,0⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(-b+d)) + 4*((-a+c)*(s+b)) + 8*((s+a)*(b)) + 6*((s+a)*(-a-d)) + 4*((s-d)*(s-d)) + 2*((s-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h2) h8))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h5 h5))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10)))
  · apply passLt paid ⟨3,0,0,1,1⟩ ⟨0,1,1,0,0⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(s+a+b)) + 2*((-b+d)*(b)) + 8*((-b+d)*(-c-d)) + 2*((s+b)*(b)) + 6*((s-d)*(b)) + 2*((d)*(d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h8))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h8))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h9 h9)))

def passT20011 (k : Nat) := (orders k).filter gateT20011
theorem countT20011k10 : (passT20011 10).length=0 := by decide +kernel
theorem countT20011k11 : (passT20011 11).length=0 := by decide +kernel
theorem countT20011k13 : (passT20011 13).length=0 := by decide +kernel
theorem countT20011k17 : (passT20011 17).length=7 := by decide +kernel
#print axioms wallsT20011

end Gate66
