import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT51111 (w : Five) : Bool :=
  Nat.blt (dot ⟨2,2,0,0,1⟩ w) (dot ⟨0,0,2,0,0⟩ w) &&
  Nat.blt (dot ⟨2,0,0,0,0⟩ w) (dot ⟨0,2,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,2,1⟩ w) (dot ⟨0,0,2,0,0⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,5⟩ w) (dot ⟨1,1,1,7,0⟩ w) &&
  Nat.blt (dot ⟨4,0,0,0,0⟩ w) (dot ⟨0,2,0,1,2⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,5⟩ w) (dot ⟨7,7,1,1,0⟩ w)

theorem wallsT51111 (h : gets k T5 ⟨true,true,true,true⟩ w) :
    gateT51111 w = true := by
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
  have h9 : 0<(-c) := by omega
  have h10 : 0<(-a-d) := by omega
  have h11 : 0<(-c-d) := by omega
  simp only [gateT51111,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨2,2,0,0,1⟩ ⟨0,0,2,0,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-c-d)) + 7*((-b+d)*(-c-d)) + 2*((s+a)*(-c)) + 7*((s+b)*(-c-d)) + (s-d)*(-c-d) + 2*((s-c-d)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h11)) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h9))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos h5 h11)) (Int.mul_pos (by decide) (Int.mul_pos h7 h11)))
  · apply passLt paid ⟨2,0,0,0,0⟩ ⟨0,2,0,0,1⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(s+b)) + 7*((-b+d)*(s+a+b)) + 2*((-b+d)*(-c)) + 2*((-b+d)*(-c-d)) + 3*((s+b)*(s+a+b)) + (s-d)*(s+a+b))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h4)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos h5 h6))
  · apply passLt paid ⟨0,0,0,2,1⟩ ⟨0,0,2,0,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-c)) + 2*((-b+d)*(-c)) + 2*((-b+d)*(-c-d)) + 2*((s+b)*(-c)) + 6*((s-d)*(-c)) + 2*((s+a+b)*(-c-d)) + 2*((s-c-d)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h9)) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_pos (by decide) (Int.mul_pos h6 h11))) (Int.mul_pos (by decide) (Int.mul_pos h7 h9)))
  · apply passLt paid ⟨0,0,0,0,5⟩ ⟨1,1,1,7,0⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(s-d)) + 24*((s+a)*(-a-d)) + 6*((-a)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h5)) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h8 h8)))
  · apply passLt paid ⟨4,0,0,0,0⟩ ⟨0,2,0,1,2⟩
    apply strictOf (g:=1) (y:=8*((-a+c)*(s+a+b)) + 6*((-a+c)*(-a-d)) + 9*((-b+d)*(s+a+b)) + 4*((-b+d)*(-c-d)) + (s+a)*(s+a) + 2*((s+a)*(s+a+b)) + 2*((s+a)*(-c-d)) + 3*((s+b)*(s+a+b)) + (s-d)*(s+a+b))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_pos (by decide) (Int.mul_pos h0 h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos h2 h2)) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos h5 h6))
  · apply passLt paid ⟨0,0,0,0,5⟩ ⟨7,7,1,1,0⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(-b+d)) + 12*((-a+c)*(s+b)) + 24*((-b+d)*(-a)) + 24*((s+a+b)*(-a)) + 6*((-a-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h1)) (Int.mul_pos (by decide) (Int.mul_pos h0 h4))) (Int.mul_pos (by decide) (Int.mul_pos h1 h8))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_pos (by decide) (Int.mul_pos h10 h10)))

def passT51111 (k : Nat) := (orders k).filter gateT51111
theorem countT51111k10 : (passT51111 10).length=7 := by decide +kernel
theorem countT51111k11 : (passT51111 11).length=11 := by decide +kernel
theorem countT51111k13 : (passT51111 13).length=30 := by decide +kernel
theorem countT51111k17 : (passT51111 17).length=100 := by decide +kernel
#print axioms wallsT51111

end Gate66
