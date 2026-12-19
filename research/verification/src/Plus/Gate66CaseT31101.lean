import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT31101 (w : Five) : Bool :=
  Nat.blt (dot ⟨1,1,0,0,0⟩ w) (dot ⟨0,0,1,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨0,0,0,1,1⟩ w) &&
  Nat.blt (dot ⟨7,0,0,3,0⟩ w) (dot ⟨0,5,1,0,3⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,1⟩ w) (dot ⟨1,1,1,1,0⟩ w) &&
  Nat.blt (dot ⟨2,1,0,0,0⟩ w) (dot ⟨0,0,1,1,0⟩ w) &&
  Nat.blt (dot ⟨2,0,0,1,0⟩ w) (dot ⟨0,1,0,0,2⟩ w) &&
  Nat.blt (dot ⟨1,0,1,0,0⟩ w) (dot ⟨0,0,0,2,1⟩ w) &&
  Nat.blt (dot ⟨13,0,1,1,0⟩ w) (dot ⟨0,11,0,0,5⟩ w)

theorem wallsT31101 (h : gets k T3 ⟨true,true,false,true⟩ w) :
    gateT31101 w = true := by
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
  have h8 : 0<(-a) := by omega
  have h9 : 0<(-b) := by omega
  have h10 : 0≤(c) := by omega
  have h11 : 0<(-c-d) := by omega
  simp only [gateT31101,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨1,1,0,0,0⟩ ⟨0,0,1,0,0⟩
    apply strictOf (g:=2) (y:=2*((-b+d)*(-b+d)) + 4*((-b+d)*(s+a+b)) + 9*((-b+d)*(-c-d)) + 9*((s+b)*(-c-d)) + (s-d)*(-c-d) + 2*((s-c-d)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h1)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos h5 h11)) (Int.mul_pos (by decide) (Int.mul_pos h7 h11)))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨0,0,0,1,1⟩
    apply strictOf (g:=1) (y:=(-b+d)*(-b+d) + 2*((-b+d)*(s+a+b)) + 2*((-b+d)*(c)) + 2*((s+b)*(c)) + 2*((s-d)*(c)) + 2*((s-c-d)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos h1 h1) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h1) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h4) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h5) h10))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10)))
  · apply passLt paid ⟨7,0,0,3,0⟩ ⟨0,5,1,0,3⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(-b+d)) + 20*((-b+d)*(s+a+b)) + 16*((-b+d)*(-c-d)) + 6*((s+b)*(s+b)) + 12*((s-d)*(s+a+b)) + 8*((-b)*(-c-d)) + 4*((-c-d)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h1)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h9 h11))) (Int.mul_pos (by decide) (Int.mul_pos h11 h11)))
  · apply passLt paid ⟨0,0,0,0,1⟩ ⟨1,1,1,1,0⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(-a)) + 2*((s+b)*(s+b)) + 4*((s-d)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h8)) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8)))
  · apply passLt paid ⟨2,1,0,0,0⟩ ⟨0,0,1,1,0⟩
    apply strictOf (g:=2) (y:=4*((-a+c)*(s+b-c-d)) + 6*((-a+c)*(c)) + 4*((-a+c)*(-c-d)) + 4*((-b+d)*(s+a+b)) + 9*((-b+d)*(-c-d)) + 9*((s+b)*(-c-d)) + (s-d)*(-c-d) + 2*((s-c-d)*(-c-d)) + 2*((-a)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10))) (Int.mul_pos (by decide) (Int.mul_pos h0 h11))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos h5 h11)) (Int.mul_pos (by decide) (Int.mul_pos h7 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h8) h10)))
  · apply passLt paid ⟨2,0,0,1,0⟩ ⟨0,1,0,0,2⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(s+a)) + 4*((-b+d)*(s+a+b)) + 2*((-b+d)*(-c-d)) + 2*((s+a)*(s+a)) + 4*((s-d)*(s+a+b)) + 2*((s+a+b)*(-a)) + 4*((-b)*(-c-d)) + (c)*(c))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h2)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_pos (by decide) (Int.mul_pos h9 h11))) (Int.mul_nonneg h10 h10))
  · apply passLt paid ⟨1,0,1,0,0⟩ ⟨0,0,0,2,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+b-c-d)) + 4*((-a+c)*(c)) + 2*((-b+d)*(s+a+b)) + (-b+d)*(c) + (s+b)*(c) + 5*((s-c-d)*(c)) + 2*((-a)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by decide) (Int.mul_pos h0 h3)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_nonneg (Int.le_of_lt h1) h10)) (Int.mul_nonneg (Int.le_of_lt h4) h10)) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h7) h10))) (Int.mul_pos (by decide) (Int.mul_pos h8 h11)))
  · apply passLt paid ⟨13,0,1,1,0⟩ ⟨0,11,0,0,5⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(-a+c)) + 12*((-a+c)*(s+a+b)) + 4*((-a+c)*(c)) + 32*((-b+d)*(s+a+b)) + 12*((-b+d)*(-c-d)) + 8*((s+a)*(s+a+b)) + 12*((s+b-c-d)*(c)) + 14*((s+b)*(s+b)) + 8*((s-d)*(s+a+b)) + 12*((-b)*(-c-d)) + 4*((c)*(c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos_of_pos_of_nonneg (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h0) h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt h3) h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h9 h11))) (Int.mul_nonneg (by decide) (Int.mul_nonneg h10 h10)))

def passT31101 (k : Nat) := (orders k).filter gateT31101
theorem countT31101k10 : (passT31101 10).length=2 := by decide +kernel
theorem countT31101k11 : (passT31101 11).length=5 := by decide +kernel
theorem countT31101k13 : (passT31101 13).length=12 := by decide +kernel
theorem countT31101k17 : (passT31101 17).length=57 := by decide +kernel
#print axioms wallsT31101

end Gate66
