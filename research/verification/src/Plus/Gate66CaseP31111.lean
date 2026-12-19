import Plus.Gate66Basic
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

def gateP31111 (w : Five) : Bool :=
  Nat.blt (dot ⟨2,1,2,0,0⟩ w) (dot ⟨0,0,0,2,0⟩ w) &&
  Nat.blt (dot ⟨5,5,0,0,0⟩ w) (dot ⟨0,0,7,1,4⟩ w) &&
  Nat.blt (dot ⟨0,1,0,0,1⟩ w) (dot ⟨0,0,1,1,0⟩ w) &&
  Nat.blt (dot ⟨1,0,0,0,0⟩ w) (dot ⟨0,0,1,0,1⟩ w) &&
  Nat.blt (dot ⟨2,5,0,0,0⟩ w) (dot ⟨0,0,7,1,1⟩ w) &&
  Nat.blt (dot ⟨0,0,0,0,1⟩ w) (dot ⟨0,0,0,1,0⟩ w) &&
  Nat.blt (dot ⟨2,0,0,0,0⟩ w) (dot ⟨0,1,1,0,2⟩ w) &&
  Nat.blt (dot ⟨1,1,1,0,0⟩ w) (dot ⟨0,0,0,1,1⟩ w)

theorem wallsP31111 (h : gets k P3 ⟨true,true,true,true⟩ w) :
    gateP31111 w = true := by
  obtain ⟨s,a,b,c,d,cell,paid⟩ := h
  simp [inCell,Range,axis,lastX,checkSign,sign] at cell
  have h0 : 0<(-a+c) := by omega
  have h1 : 0<(-b+d) := by omega
  have h2 : 0<(s+a) := by omega
  have h3 : 0<(s-c) := by omega
  have h4 : 0<(s+b) := by omega
  have h5 : 0<(s-d) := by omega
  have h6 : 0<(s+a+b) := by omega
  have h7 : 0<(s-c-d) := by omega
  have h8 : 0<(-b) := by omega
  have h9 : 0<(-d) := by omega
  have h10 : 0<(-a-d) := by omega
  have h11 : 0<(-b-c) := by omega
  simp only [gateP31111,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply passLt paid ⟨2,1,2,0,0⟩ ⟨0,0,0,2,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(s+a+b)) + 5*((-a+c)*(-d)) + 2*((-a+c)*(-a-d)) + 2*((-b+d)*(-d)) + (s+a)*(-d) + 7*((s-c)*(-d)) + 2*((s-d)*(-d)) + 2*((s+a+b)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h6)) (Int.mul_pos (by decide) (Int.mul_pos h0 h9))) (Int.mul_pos (by decide) (Int.mul_pos h0 h10))) (Int.mul_pos (by decide) (Int.mul_pos h1 h9))) (Int.mul_pos h2 h9)) (Int.mul_pos (by decide) (Int.mul_pos h3 h9))) (Int.mul_pos (by decide) (Int.mul_pos h5 h9))) (Int.mul_pos (by decide) (Int.mul_pos h6 h10)))
  · apply passLt paid ⟨5,5,0,0,0⟩ ⟨0,0,7,1,4⟩
    apply strictOf (g:=1) (y:=18*((-b+d)*(s+a+b)) + 24*((-b+d)*(-b-c)) + 3*((s+a)*(s+a+b)) + 24*((s+b)*(-b-c)) + 3*((s+a+b)*(-b)) + 6*((-b)*(-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8))) (Int.mul_pos (by decide) (Int.mul_pos h8 h9)))
  · apply passLt paid ⟨0,1,0,0,1⟩ ⟨0,0,1,1,0⟩
    apply strictOf (g:=1) (y:=2*((-a+c)*(-a-d)) + 2*((-a+c)*(-b-c)) + 4*((s+a)*(-a-d)) + 2*((s-c)*(-b-c)) + 2*((s+b)*(-b-c)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h10)) (Int.mul_pos (by decide) (Int.mul_pos h0 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos (by decide) (Int.mul_pos h3 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11)))
  · apply passLt paid ⟨1,0,0,0,0⟩ ⟨0,0,1,0,1⟩
    apply strictOf (g:=1) (y:=4*((-b+d)*(s+a+b)) + 4*((-b+d)*(-b-c)) + (s+a)*(s+a+b) + (s-c)*(s+b) + (s+b)*(-b-c) + (s+a+b)*(-b))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos h2 h6)) (Int.mul_pos h3 h4)) (Int.mul_pos h4 h11)) (Int.mul_pos h6 h8))
  · apply passLt paid ⟨2,5,0,0,0⟩ ⟨0,0,7,1,1⟩
    apply strictOf (g:=1) (y:=6*((-b+d)*(s+a+b)) + 6*((-b+d)*(s-c-d)) + 12*((-b+d)*(-b-c)) + 24*((s+b)*(-b-c)) + 6*((-d)*(-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h6)) (Int.mul_pos (by decide) (Int.mul_pos h1 h7))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h4 h11))) (Int.mul_pos (by decide) (Int.mul_pos h9 h9)))
  · apply passLt paid ⟨0,0,0,0,1⟩ ⟨0,0,0,1,0⟩
    apply strictOf (g:=1) (y:=2*((-b+d)*(-a-d)) + 2*((s+a)*(-a-d)) + (s+b)*(s+a+b) + (s+b)*(-d) + (s+b)*(-a-d) + 2*((s-d)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h1 h10)) (Int.mul_pos (by decide) (Int.mul_pos h2 h10))) (Int.mul_pos h4 h6)) (Int.mul_pos h4 h9)) (Int.mul_pos h4 h10)) (Int.mul_pos (by decide) (Int.mul_pos h5 h10)))
  · apply passLt paid ⟨2,0,0,0,0⟩ ⟨0,1,1,0,2⟩
    apply strictOf (g:=1) (y:=(-a+c)*(s+a+b) + 8*((-b+d)*(s+a+b)) + 6*((-b+d)*(-b-c)) + 3*((s+a)*(s+a+b)) + (s-c)*(s+a+b) + (s+b)*(s+b) + 2*((s+b)*(-a-d)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos h0 h6) (Int.mul_pos (by decide) (Int.mul_pos h1 h6))) (Int.mul_pos (by decide) (Int.mul_pos h1 h11))) (Int.mul_pos (by decide) (Int.mul_pos h2 h6))) (Int.mul_pos h3 h6)) (Int.mul_pos h4 h4)) (Int.mul_pos (by decide) (Int.mul_pos h4 h10)))
  · apply passLt paid ⟨1,1,1,0,0⟩ ⟨0,0,0,1,1⟩
    apply strictOf (g:=1) (y:=4*((-a+c)*(-d)) + 2*((s+a)*(-b)) + 4*((s-c)*(-d)) + 2*((s+a+b)*(-b)))
    · simp [charge,evaluateFive,sq] <;> grind
    · decide
    exact (Int.add_pos (Int.add_pos (Int.add_pos (Int.mul_pos (by decide) (Int.mul_pos h0 h9)) (Int.mul_pos (by decide) (Int.mul_pos h2 h8))) (Int.mul_pos (by decide) (Int.mul_pos h3 h9))) (Int.mul_pos (by decide) (Int.mul_pos h6 h8)))

def passP31111 (k : Nat) := (orders k).filter gateP31111
theorem countP31111k10 : (passP31111 10).length=8 := by decide +kernel
theorem countP31111k11 : (passP31111 11).length=13 := by decide +kernel
theorem countP31111k13 : (passP31111 13).length=32 := by decide +kernel
theorem countP31111k17 : (passP31111 17).length=120 := by decide +kernel
#print axioms wallsP31111

end Gate66
