import Plus.Work69Bezout
import Plus.Ring65Weights
open Ring65
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def cutZ111 (w : Five) : Bool :=
  Nat.blt (9) (2*w.center+1*w.bottom+1*w.right) &&
  Nat.blt (2*w.bottom+2*w.right+1*w.top) (9) &&
  Nat.blt (1*w.top) (1*w.bottom+1*w.right)

theorem certifyZ111 {a b c d : Rat} {w : Five}
    (h1 : 0< 1-c)
    (h3 : 0< 1-d)
    (h5 : 0< -c-d+1)
    (h6 : 0< -a+c)
    (h7 : 0< -b+d)
    (h9 : 0≤ a)
    (h10 : 0≤ a+b)
    (h11 : 0≤ d)
    (e0 : 3*(4*a-b^2+2*b+2)=2*w.center)
    (e1 : 3*(-2*a*b-2*a+2*b-c^2+2*c+1)=2*w.bottom)
    (e2 : 3*(2*b*c-2*b+c^2-2*c*d-2*c-d^2+2*d+1)=2*w.right)
    (e3 : 3*(2*c*d-2*c+2*d^2-4*d+2)=2*w.top)
    : cutZ111 w=true ∧ w.center+w.bottom+w.right+w.top<9 := by
  have h12 : (0:Rat)<1 := by decide
  constructor
  case right =>
    rw [← Rat.natCast_lt_natCast]
    simp only [Rat.natCast_add,Rat.natCast_ofNat]
    have hp : 0<((6*((1-d)*(-b+d))) + (6*((1-d)*(-a+c))) + (6*((-a+c)*(-b+d))) + (3*((-b+d)*(-b+d))) : Rat) := (addP (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h3 h7)) (Rat.mul_pos (by decide) (Rat.mul_pos h3 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h7 h7)))
    grind
  simp only [cutZ111,Bool.and_eq_true,and_assoc]
  refine ⟨?_ ,?_ ,?_⟩
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((3*((1-c)*(-b+d))) + (3*((-c-d+1)*(-b+d))) + (9*((a+b)*(1))) + (9*((1-d)*(a+b))) + (6*((-b+d)*(a+b))) + (3*((a)*(d))) : Rat) := (sharp (sharp (sharp (sharp (addP (Rat.mul_pos (by decide) (Rat.mul_pos h1 h7)) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h7))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h10 (Rat.le_of_lt h12)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h3) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h7) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h9 h11)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((6*((-c-d+1)*(-a+c))) + (6*((-a+c)*(-a+c))) + (12*((-a+c)*(-b+d))) + (6*((a)*(d))) + (6*((-a+c)*(a))) + (18*((a)*(1))) : Rat) := (sharp (sharp (sharp (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h5 h6)) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h9 h11))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h6) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h9 (Rat.le_of_lt h12))))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add]
    have hp : 0<((6*((1-c)*(-a+c))) + (6*((-a+c)*(-a+c))) + (9*((-c-d+1)*(d))) + (6*((d)*(1))) + (6*((-a+c)*(a+b))) + (3*((1-c)*(d))) : Rat) := (sharp (sharp (sharp (sharp (addP (Rat.mul_pos (by decide) (Rat.mul_pos h1 h6)) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h6))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h5) h11))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h11 (Rat.le_of_lt h12)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h6) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h1) h11)))
    grind

end Branch69
