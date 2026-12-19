import Plus.Work69Bezout
import Plus.Ring65Weights
open Ring65
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def cutZ011 (w : Five) : Bool :=
  Nat.blt (9) (2*w.center+1*w.bottom+1*w.right) &&
  Nat.blt (2*w.center+1*w.top) (9) &&
  Nat.blt (1*w.center+3*w.right+1*w.top) (12+1*w.bottom)

theorem certifyZ011 {a b c d : Rat} {w : Five}
    (h0 : 0< a+1)
    (h1 : 0< 1-c)
    (h2 : 0< b+1)
    (h3 : 0< 1-d)
    (h4 : 0< a+b+1)
    (h5 : 0< -c-d+1)
    (h6 : 0< -a+c)
    (h7 : 0< -b+d)
    (h9 : 0≤ -a)
    (h10 : 0≤ a+b)
    (e0 : 3*(a^2+4*a-b^2+2*b+2)=2*w.center)
    (e1 : 3*(-a^2-2*a*b-2*a+2*b-c^2+2*c+1)=2*w.bottom)
    (e2 : 3*(2*b*c-2*b+c^2-2*c*d-2*c-d^2+2*d+1)=2*w.right)
    (e3 : 3*(2*c*d-2*c+2*d^2-4*d+2)=2*w.top)
    : cutZ011 w=true ∧ w.center+w.bottom+w.right+w.top<9 := by
  have h12 : (0:Rat)<1 := by decide
  constructor
  case right =>
    rw [← Rat.natCast_lt_natCast]
    simp only [Rat.natCast_add,Rat.natCast_ofNat]
    have hp : 0<((6*((1-d)*(-b+d))) + (6*((1-d)*(-a+c))) + (6*((-a+c)*(-b+d))) + (3*((-b+d)*(-b+d))) : Rat) := (addP (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h3 h7)) (Rat.mul_pos (by decide) (Rat.mul_pos h3 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h7 h7)))
    grind
  simp only [cutZ011,Bool.and_eq_true,and_assoc]
  refine ⟨?_ ,?_ ,?_⟩
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((6*((-c-d+1)*(-b+d))) + (3*((-b+d)*(-b+d))) + (9*((1-d)*(a+b))) + (9*((-b+d)*(a+b))) + (6*((a+b)*(1))) + (3*((a+1)*(a+b))) : Rat) := (sharp (sharp (sharp (sharp (addP (Rat.mul_pos (by decide) (Rat.mul_pos h5 h7)) (Rat.mul_pos (by decide) (Rat.mul_pos h7 h7))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h3) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h7) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h10 (Rat.le_of_lt h12)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h10)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((6*((-c-d+1)*(-a+c))) + (6*((-b+d)*(-b+d))) + (6*((-a+c)*(-a+c))) + (12*((-c-d+1)*(-b+d))) + (12*((-a+c)*(-b+d))) + (6*((-c-d+1)*(-a))) + (12*((a+b+1)*(-a))) : Rat) := (sharp (sharp (addP (addP (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h5 h6)) (Rat.mul_pos (by decide) (Rat.mul_pos h7 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h5) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h4) h9)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((6*((a+b+1)*(-a+c))) + (6*((1-d)*(-b+d))) + (6*((-c-d+1)*(-c-d+1))) + (3*((-b+d)*(-b+d))) + (18*((b+1)*(-a+c))) + (18*((-c-d+1)*(-a+c))) + (18*((-a+c)*(-b+d))) + (24*((1-c)*(a+b))) : Rat) := (sharp (addP (addP (addP (addP (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h4 h6)) (Rat.mul_pos (by decide) (Rat.mul_pos h3 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h5))) (Rat.mul_pos (by decide) (Rat.mul_pos h7 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h2 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h1) h10)))
    grind

end Branch69
