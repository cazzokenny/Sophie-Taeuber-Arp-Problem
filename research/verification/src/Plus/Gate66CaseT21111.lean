import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT21111 (w : Five) : Bool :=
  Nat.blt (dot ⟨7,3,5,0,0⟩ w) (dot ⟨0,0,0,5,1⟩ w) &&
  Nat.blt (dot ⟨7,4,0,0,1⟩ w) (dot ⟨0,0,5,2,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,0,0⟩ w) (dot ⟨0,1,0,0,1⟩ w) &&
  Nat.blt (dot ⟨5,5,0,0,0⟩ w) (dot ⟨0,0,7,1,1⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,1⟩ w) (dot ⟨1,1,0,1,0⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,1⟩ w) (dot ⟨0,0,1,1,0⟩ w) &&
  Nat.blt (dot ⟨1,1,3,0,1⟩ w) (dot ⟨0,0,0,3,0⟩ w)

theorem wallsT21111 (h : gets k T2 ⟨true,true,true,true⟩ w) :
    gateT21111 w = true := by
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
  have h9 : 0<(-d) := by omega
  have h10 : 0<(-a-d) := by omega
  have h11 : 0<(-c-d) := by omega
  simp only [gateT21111,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨7,3,5,0,0⟩ ⟨0,0,0,5,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-a+c)) + 2*((-a+c)*(s+b-c-d)) + 2*((-a+c)*(s+a+b)) + 13*((-a+c)*(-d)) + 5*((-b+d)*(s+a+b)) + 13*((-b+d)*(-d)) + 4*((-b+d)*(-c-d)) + 10*((s+b)*(-d)) + 3*((s+a+b)*(-b)) + 4*((s+a+b)*(-a-d)) + 15*((s-c-d)*(-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h0 h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_pos (by decide) (Int.mul_pos h6 h10))) (Int.mul_pos (by decide) (Int.mul_pos h7 h9)))
  · apply passLt paid ⟨7,4,0,0,1⟩ ⟨0,0,5,2,0⟩
    apply strictOf (g:=2) (y:=18*((-a+c)*(-d)) + 12*((-b+d)*(s+a+b)) + 39*((-b+d)*(-c-d)) + 6*((s+a)*(-c-d)) + 6*((s+b-c-d)*(-a-d)) + 27*((s+b)*(-c-d)) + 3*((s-d)*(-c-d)) + 6*((s+a+b)*(-a-d)) + 6*((-d)*(-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h9)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos (by decide) (Int.mul_pos h3 h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h11))) (Int.mul_pos (by decide) (Int.mul_pos h6 h10))) (Int.mul_pos (by decide) (Int.mul_pos h9 h9)))
  · apply passLt paid ⟨1,0,0,0,0⟩ ⟨0,1,0,0,1⟩
    apply strictOf (g:=2) (y:=4*((-a+c)*(s+b)) + 2*((-b+d)*(-b+d)) + 9*((-b+d)*(s+a+b)) + 4*((-b+d)*(-c-d)) + 2*((s+a)*(s+a+b)) + 3*((s+b)*(s+a+b)) + (s-d)*(s+a+b))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h4)) (Int.mul_pos (by decide) (Int.mul_pos h1 h1))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos h5 h6))
  · apply passLt paid ⟨5,5,0,0,0⟩ ⟨0,0,7,1,1⟩
    apply strictOf (g:=1) (y:=6*((-b+d)*(-b+d)) + 12*((-b+d)*(s+a+b)) + 24*((-b+d)*(-c-d)) + 24*((s+b)*(-c-d)) + 6*((-d)*(-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h1)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h9 h9)))
  · apply passLt paid ⟨0,0,1,0,1⟩ ⟨1,1,0,1,0⟩
    apply strictOf (g:=1) (y:=3*((-a+c)*(-b+d)) + 3*((-a+c)*(s+b)) + (-a+c)*(s-d) + 2*((s+a)*(-a-d)) + 2*((s+b-c-d)*(-d)) + 2*((s+b)*(s+a+b)) + 2*((-b)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_pos h0 h5)) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h3 h9))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h8 h10)))
  · apply passLt paid ⟨1,1,0,0,1⟩ ⟨0,0,1,1,0⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(-c-d)) + 2*((s+a)*(-a-d)) + 4*((s+b)*(-c-d)) + 2*((s-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h11)) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10)))
  · apply passLt paid ⟨1,1,3,0,1⟩ ⟨0,0,0,3,0⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s-d)) + 6*((-b+d)*(-d)) + 4*((s+a)*(-a-d)) + 2*((s+b-c-d)*(-d)) + 4*((s+b)*(-d)) + 6*((s-c-d)*(-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h3 h9))) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h7 h9)))

def passT21111 (k : Nat) := (orders k).filter gateT21111
theorem countT21111k10 : (passT21111 10).length=4 := by decide +kernel
theorem countT21111k11 : (passT21111 11).length=8 := by decide +kernel
theorem countT21111k13 : (passT21111 13).length=20 := by decide +kernel
theorem countT21111k17 : (passT21111 17).length=77 := by decide +kernel
#print axioms wallsT21111

end Gate66
