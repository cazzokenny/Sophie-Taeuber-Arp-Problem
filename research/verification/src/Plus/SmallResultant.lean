import Plus.SmallMod
open Poly Junction Peel
namespace Few
set_option maxHeartbeats 2400000
variable {x y A B C D E F : Rat}
theorem obstruction (p : 0<x) : P7 x 1≠0 ∧ P8 x 1≠0 := by
  obtain ⟨a,b,_,r,l⟩ := reduced (Rat.le_of_lt p)
  obtain ⟨u,v⟩ := modular r
  constructor
  · intro z
    apply u;apply Rat.intCast_inj.mp
    have t := congrArg (fun i : Rat => i*(b:Rat)^7) z;dsimp only at t
    unfold P7 at *
    simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_natCast,
      Rat.intCast_ofNat,Rat.intCast_pow,←l];grind
  intro z
  apply v;apply Rat.intCast_inj.mp
  have t := congrArg (fun i : Rat => i*(b:Rat)^8) z;dsimp only at t
  unfold P8 at *
  simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_natCast,
    Rat.intCast_ofNat,Rat.intCast_pow,←l];grind

theorem resultant (l : A*y^2+B*y+C=0) (r : D*y^2+E*y+F=0) :
    (A*F-C*D)^2-(A*E-B*D)*(B*F-C*E)=0 := by
  rw [show C= -A*y^2-B*y by grind,show F= -D*y^2-E*y by grind];grind

def sidePoly (x y : Rat) :=
  (-4*x)*y^2+(4*x^2+16*x-3)*y+(-4*x^3-3*x)=0
theorem firstTop (p : 0<x) (a : sidePoly x y)
    (b : (-8*x)*y^2+(4*x^2+24*x-3)*y+(-4*x^2-13*x+3)=0) : False := by
  unfold sidePoly at a
  have f := resultant a b
  have e : 4*x*P7 x 1=0 := by unfold P7;grind
  exact (obstruction p).1 (canc (show 0<4*x by grind) (by grind))

theorem nextTop (p : 0<x) (a : sidePoly x y)
    (b : (64*x^2)*y^2+(-256*x^2)*y+(-16*x^4+168*x^2-9)=0) : False := by
  unfold sidePoly at a
  have f := resultant a b
  have e : 16*x^2*P8 x 1=0 := by unfold P8;grind
  have := Rat.mul_pos p p
  exact (obstruction p).2 (canc (show 0<16*x^2 by grind) (by grind))
#print axioms obstruction
#print axioms nextTop
end Few
