import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT31111 (w : Five) : Bool :=
  Nat.blt (dot ⟨2,0,0,1,0⟩ w) (dot ⟨0,1,0,0,2⟩ w) &&
  Nat.blt (dot ⟨1,1,0,0,0⟩ w) (dot ⟨0,0,1,0,0⟩ w) &&
  Nat.blt (dot ⟨2,0,0,0,0⟩ w) (dot ⟨0,1,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,8,5⟩ w) (dot ⟨1,1,7,0,0⟩ w) &&
  Nat.blt (dot ⟨5,0,0,0,0⟩ w) (dot ⟨0,1,1,1,1⟩ w) &&
  Nat.blt (dot ⟨0,2,0,0,0⟩ w) (dot ⟨1,0,1,1,1⟩ w) &&
  Nat.blt (dot ⟨2,0,0,5,2⟩ w) (dot ⟨0,1,4,0,0⟩ w)

theorem wallsT31111 (h : gets k T3 ⟨true,true,true,true⟩ w) :
    gateT31111 w = true := by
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
  have h10 : 0<(-c) := by omega
  have h11 : 0<(-c-d) := by omega
  simp only [gateT31111,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨2,0,0,1,0⟩ ⟨0,1,0,0,2⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(s+a)) + 4*((-b+d)*(s+a+b)) + 2*((-b+d)*(-c-d)) + 2*((s+a)*(s+a)) + 4*((s-d)*(s+a+b)) + 2*((s+a+b)*(-a)) + 4*((-b)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h2)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_pos (by decide) (Int.mul_pos h9 h11)))
  · apply passLt paid ⟨1,1,0,0,0⟩ ⟨0,0,1,0,0⟩
    apply strictOf (g:=2) (y:=2*((-a+c)*(-c-d)) + 2*((-b+d)*(s+a)) + 7*((-b+d)*(-c-d)) + 2*((s+a)*(-c)) + 7*((s+b)*(-c-d)) + (s-d)*(-c-d) + 2*((s+a+b)*(-b)) + 2*((s-c-d)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h11)) (Int.mul_pos (by decide) (Int.mul_pos h1 h2))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos h5 h11)) (Int.mul_pos (by decide) (Int.mul_pos h6 h9))) (Int.mul_pos (by decide) (Int.mul_pos h7 h11)))
  · apply passLt paid ⟨2,0,0,0,0⟩ ⟨0,1,0,0,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-a+c)) + 2*((-a+c)*(s+a+b)) + 2*((-a+c)*(-c-d)) + 4*((-b+d)*(s+a+b)) + 2*((-b+d)*(-c-d)) + (s+a)*(s+a) + (s+b)*(s+a+b) + 2*((s-d)*(s+a+b)) + (s+a+b)*(-a) + 2*((-b)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h0 h11))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos h2 h2)) (Int.mul_pos h4 h6)) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos h6 h8)) (Int.mul_pos (by decide) (Int.mul_pos h9 h11)))
  · apply passLt paid ⟨0,0,0,8,5⟩ ⟨1,1,7,0,0⟩
    apply strictOf (g:=1) (y:=12*((-a+c)*(-c)) + 6*((-b+d)*(-a)) + 3*((-b+d)*(-c)) + 6*((-b+d)*(-c-d)) + 6*((s+a)*(-c-d)) + 6*((s+b-c-d)*(s+a+b)) + 3*((s+b)*(-c)) + 15*((s-d)*(-c)) + 12*((s-c-d)*(-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h10)) (Int.mul_pos (by decide) (Int.mul_pos h1 h8))) (Int.mul_pos (by decide) (Int.mul_pos h1 h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos (by decide) (Int.mul_pos h3 h6))) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10))) (Int.mul_pos (by decide) (Int.mul_pos h7 h10)))
  · apply passLt paid ⟨5,0,0,0,0⟩ ⟨0,1,1,1,1⟩
    apply strictOf (g:=2) (y:=12*((-a+c)*(-a+c)) + 6*((-a+c)*(s+a+b)) + 12*((-a+c)*(-c-d)) + 15*((-b+d)*(s+a+b)) + 18*((-b+d)*(-c-d)) + 3*((s+b)*(s+a+b)) + 9*((s-d)*(s+a+b)) + 6*((s-d)*(-c-d)) + 6*((s+a+b)*(-a)) + 6*((-a)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h0 h11))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h11))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_pos (by decide) (Int.mul_pos h8 h11)))
  · apply passLt paid ⟨0,2,0,0,0⟩ ⟨1,0,1,1,1⟩
    apply strictOf (g:=1) (y:=3*((-b+d)*(-b)) + 3*((s+b)*(-b)) + 6*((s+b)*(-c-d)) + 3*((s-d)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h9)) (Int.mul_pos (by decide) (Int.mul_pos h4 h9))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9)))
  · apply passLt paid ⟨2,0,0,5,2⟩ ⟨0,1,4,0,0⟩
    apply strictOf (g:=1) (y:=3*((-b+d)*(-c)) + 6*((-b+d)*(-c-d)) + 9*((s+b)*(-c)) + 6*((s-d)*(s+a+b)) + 15*((s-d)*(-c)) + 6*((-b)*(-c-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h10)) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10))) (Int.mul_pos (by decide) (Int.mul_pos h9 h11)))

def passT31111 (k : Nat) := (orders k).filter gateT31111
theorem countT31111k10 : (passT31111 10).length=5 := by decide +kernel
theorem countT31111k11 : (passT31111 11).length=9 := by decide +kernel
theorem countT31111k13 : (passT31111 13).length=22 := by decide +kernel
theorem countT31111k17 : (passT31111 17).length=92 := by decide +kernel
#print axioms wallsT31111

end Gate66
