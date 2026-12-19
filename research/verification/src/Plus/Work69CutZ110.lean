import Plus.Work69Bezout
import Plus.Ring65Weights
open Ring65
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def cutZ110 (w : Five) : Bool :=
  Nat.blt (9+1*w.top) (3*w.center+2*w.bottom) &&
  Nat.blt (1*w.center+2*w.bottom+5*w.right) (9+2*w.top) &&
  Nat.blt (2*w.center+5*w.bottom+5*w.right) (21) &&
  Nat.blt (18) (4*w.center+5*w.bottom+1*w.top)

theorem certifyZ110 {a b c d : Rat} {w : Five}
    (h1 : 0< 1-c)
    (h2 : 0< b+1)
    (h3 : 0< 1-d)
    (h5 : 0< -c-d+1)
    (h6 : 0< -a+c)
    (h7 : 0< -b+d)
    (h10 : 0≤ a+b)
    (h11 : 0≤ -d)
    (e0 : 3*(4*a-b^2+2*b+2)=2*w.center)
    (e1 : 3*(-2*a*b-2*a+2*b-c^2+2*c+1)=2*w.bottom)
    (e2 : 3*(2*b*c-2*b+c^2-2*c*d-2*c+2*d+1)=2*w.right)
    (e3 : 3*(2*c*d-2*c+d^2-4*d+2)=2*w.top)
    : cutZ110 w=true ∧ w.center+w.bottom+w.right+w.top<9 := by
  have h12 : (0:Rat)<1 := by decide
  constructor
  case right =>
    rw [← Rat.natCast_lt_natCast]
    simp only [Rat.natCast_add,Rat.natCast_ofNat]
    have hp : 0<((6*((1-d)*(-b+d))) + (6*((1-d)*(-a+c))) + (6*((-a+c)*(-b+d))) + (3*((-b+d)*(-b+d))) : Rat) := (addP (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h3 h7)) (Rat.mul_pos (by decide) (Rat.mul_pos h3 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h7 h7)))
    grind
  simp only [cutZ110,Bool.and_eq_true,and_assoc]
  refine ⟨?_ ,?_ ,?_ ,?_⟩
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((9*((-b+d)*(-b+d))) + (6*((1-c)*(-a+c))) + (18*((-a+c)*(-b+d))) + (12*((-c-d+1)*(-b+d))) + (12*((-c-d+1)*(-a+c))) + (12*((-a+c)*(-a+c))) + (6*((1-d)*(a+b))) + (6*((-c-d+1)*(a+b))) + (30*((a+b)*(1))) + (18*((-b+d)*(a+b))) + (12*((-a+c)*(a+b))) : Rat) := (sharp (sharp (sharp (sharp (sharp (addP (addP (addP (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h7 h7)) (Rat.mul_pos (by decide) (Rat.mul_pos h1 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h6))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h3) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h5) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h10 (Rat.le_of_lt h12)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h7) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h6) h10)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((9*((-b+d)*(-b+d))) + (3*((-c-d+1)*(-c-d+1))) + (18*((-a+c)*(-b+d))) + (12*((-c-d+1)*(-a+c))) + (6*((-c-d+1)*(-d))) + (6*((-b+d)*(a+b))) + (24*((1-c)*(-d))) + (18*((-d)*(1))) + (12*((1-c)*(a+b))) + (12*((-b+d)*(-d))) : Rat) := (sharp (sharp (sharp (sharp (sharp (sharp (addP (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h7 h7)) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h5))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h6))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h5) h11))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h7) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h1) h11))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h11 (Rat.le_of_lt h12)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h1) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h7) h11)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((48*((-a+c)*(-b+d))) + (24*((-b+d)*(-b+d))) + (18*((-c-d+1)*(-b+d))) + (6*((b+1)*(a+b))) + (6*((-b+d)*(-d))) + (24*((1-c)*(-d))) + (24*((-d)*(1))) + (24*((-b+d)*(a+b))) + (24*((-a+c)*(-d))) : Rat) := (sharp (sharp (sharp (sharp (sharp (sharp (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7)) (Rat.mul_pos (by decide) (Rat.mul_pos h7 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h7))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h2) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h7) h11))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h1) h11))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h11 (Rat.le_of_lt h12)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h7) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h6) h11)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((9*((-c-d+1)*(-c-d+1))) + (6*((-c-d+1)*(-b+d))) + (6*((-c-d+1)*(-a+c))) + (36*((1-c)*(-a+c))) + (18*((-a+c)*(-a+c))) + (6*((1-c)*(a+b))) + (36*((a+b)*(1))) + (18*((-c-d+1)*(a+b))) + (18*((-a+c)*(a+b))) + (12*((-b+d)*(a+b))) : Rat) := (sharp (sharp (sharp (sharp (sharp (addP (addP (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h5 h5)) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h1 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h6))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h1) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h10 (Rat.le_of_lt h12)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h5) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h6) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h7) h10)))
    grind

end Branch69
