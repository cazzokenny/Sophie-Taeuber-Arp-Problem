import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateT11111 (w : Five) : Bool :=
  Nat.blt (dot ⟨3,1,3,0,0⟩ w) (dot ⟨0,0,0,3,1⟩ w) &&
  Nat.blt (dot ⟨5,5,0,0,0⟩ w) (dot ⟨0,0,7,1,1⟩ w) &&
  Nat.blt (dot ⟨3,0,0,1,0⟩ w) (dot ⟨0,1,1,0,3⟩ w) &&
  Nat.blt (dot ⟨3,0,0,0,0⟩ w) (dot ⟨0,2,0,0,1⟩ w) &&
  Nat.blt (dot ⟨0,0,1,0,0⟩ w) (dot ⟨0,0,0,1,0⟩ w) &&
  Nat.blt (dot ⟨2,1,0,0,0⟩ w) (dot ⟨0,0,1,1,0⟩ w) &&
  Nat.blt (dot ⟨1,1,1,0,0⟩ w) (dot ⟨0,0,0,1,1⟩ w) &&
  Nat.blt (dot ⟨4,0,0,1,0⟩ w) (dot ⟨0,2,2,0,2⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,1⟩ w) (dot ⟨1,1,1,1,0⟩ w)

theorem wallsT11111 (h : gets k T1 ⟨true,true,true,true⟩ w) :
    gateT11111 w = true := by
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
  have h10 : 0<(-d) := by omega
  have h11 : 0<(-c-d) := by omega
  simp only [gateT11111,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨3,1,3,0,0⟩ ⟨0,0,0,3,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-a+c)) + 2*((-a+c)*(s+b-c-d)) + 2*((-a+c)*(s+a+b)) + 4*((-a+c)*(-d)) + 6*((-b+d)*(-d)) + 2*((s+b)*(-d)) + 4*((s+a+b)*(-b)) + 6*((s-c-d)*(-d)) + 6*((-a)*(-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h0 h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h10))) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_pos (by decide) (Int.mul_pos h6 h9))) (Int.mul_pos (by decide) (Int.mul_pos h7 h10))) (Int.mul_pos (by decide) (Int.mul_pos h8 h10)))
  · apply passLt paid ⟨5,5,0,0,0⟩ ⟨0,0,7,1,1⟩
    apply strictOf (g:=1) (y:=6*((-b+d)*(-b+d)) + 12*((-b+d)*(s+a+b)) + 24*((-b+d)*(-c-d)) + 24*((s+b)*(-c-d)) + 6*((-d)*(-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h1)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h10 h10)))
  · apply passLt paid ⟨3,0,0,1,0⟩ ⟨0,1,1,0,3⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(-b+d)) + 8*((-b+d)*(s+a+b)) + 8*((-b+d)*(-c-d)) + 4*((s+a)*(s+a)) + 4*((s-d)*(s+a+b)) + 4*((s+a+b)*(-a)) + 2*((-d)*(-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h1)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h2))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_pos (by decide) (Int.mul_pos h10 h10)))
  · apply passLt paid ⟨3,0,0,0,0⟩ ⟨0,2,0,0,1⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-a+c)) + 2*((-a+c)*(s+b-c-d)) + 2*((-a+c)*(s+a+b)) + 7*((-b+d)*(s+a+b)) + 4*((-b+d)*(-c-d)) + 3*((s+b)*(s+a+b)) + 3*((s-d)*(s+a+b)) + 2*((-b)*(-c-d)) + (-d)*(-d))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h0)) (Int.mul_pos (by decide) (Int.mul_pos h0 h3))) (Int.mul_pos (by decide) (Int.mul_pos h0 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h6))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h9 h11))) (Int.mul_pos h10 h10))
  · apply passLt paid ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩
    apply strictOf (g:=1) (y:=(-a+c)*(-b+d) + (-a+c)*(s+b) + (-a+c)*(s-d) + (-b+d)*(-d) + (s+b-c-d)*(-d) + (s-c-d)*(-d) + 2*((-a)*(-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos h0 h1) (Int.mul_pos h0 h4)) (Int.mul_pos h0 h5)) (Int.mul_pos h1 h10)) (Int.mul_pos h3 h10)) (Int.mul_pos h7 h10)) (Int.mul_pos (by decide) (Int.mul_pos h8 h10)))
  · apply passLt paid ⟨2,1,0,0,0⟩ ⟨0,0,1,1,0⟩
    apply strictOf (g:=2) (y:=6*((-a+c)*(-d)) + 7*((-b+d)*(-c-d)) + 4*((s+a)*(-c-d)) + 4*((s+b-c-d)*(-a)) + 3*((s+b)*(-c-d)) + (s-d)*(-c-d) + 4*((s+a+b)*(-b)) + 6*((-a)*(-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h10)) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h11))) (Int.mul_pos (by decide) (Int.mul_pos h3 h8))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos h5 h11)) (Int.mul_pos (by decide) (Int.mul_pos h6 h9))) (Int.mul_pos (by decide) (Int.mul_pos h8 h10)))
  · apply passLt paid ⟨1,1,1,0,0⟩ ⟨0,0,0,1,1⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(s+a+b)) + 2*((-b+d)*(-d)) + 2*((s+a)*(-b)) + 4*((s+b)*(-d)) + 2*((s-d)*(-d)) + 2*((-a)*(-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_pos (by decide) (Int.mul_pos h1 h10))) (Int.mul_pos (by decide) (Int.mul_pos h2 h9))) (Int.mul_pos (by decide) (Int.mul_pos h4 h10))) (Int.mul_pos (by decide) (Int.mul_pos h5 h10))) (Int.mul_pos (by decide) (Int.mul_pos h8 h10)))
  · apply passLt paid ⟨4,0,0,1,0⟩ ⟨0,2,2,0,2⟩
    apply strictOf (g:=1) (y:=3*((-b+d)*(-b+d)) + 12*((-b+d)*(s+a+b)) + 12*((-b+d)*(-c-d)) + 3*((s+b)*(s+b)) + 6*((s-d)*(s+a+b)) + 3*((-d)*(-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h1)) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_pos (by decide) (Int.mul_pos h5 h6))) (Int.mul_pos (by decide) (Int.mul_pos h10 h10)))
  · apply passLt paid ⟨0,0,0,0,1⟩ ⟨1,1,1,1,0⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(-a)) + 2*((s+b)*(s+b)) + 4*((s-d)*(-a)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h8)) (Int.mul_pos (by decide) (Int.mul_pos h4 h4))) (Int.mul_pos (by decide) (Int.mul_pos h5 h8)))

def passT11111 (k : Nat) := (orders k).filter gateT11111
theorem countT11111k10 : (passT11111 10).length=4 := by decide +kernel
theorem countT11111k11 : (passT11111 11).length=9 := by decide +kernel
theorem countT11111k13 : (passT11111 13).length=22 := by decide +kernel
theorem countT11111k17 : (passT11111 17).length=83 := by decide +kernel
#print axioms wallsT11111

end Gate66
