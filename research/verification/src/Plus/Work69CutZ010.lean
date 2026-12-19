import Plus.Work69Bezout
import Plus.Ring65Weights
open Ring65
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def cutZ010 (w : Five) : Bool :=
  Nat.blt (33+9*w.top) (17*w.center+7*w.bottom+3*w.right) &&
  Nat.blt (1*w.center+1*w.bottom+1*w.right) (6) &&
  Nat.blt (47*w.center+6*w.right) (90+57*w.bottom) &&
  Nat.blt (3) (1*w.center+1*w.bottom) &&
  Nat.blt (66) (20*w.center+8*w.bottom+9*w.right+1*w.top)

theorem certifyZ010 {a b c d : Rat} {w : Five}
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
    (h11 : 0≤ -d)
    (_e0 : 3*(a^2+4*a-b^2+2*b+2)=2*w.center)
    (_e1 : 3*(-a^2-2*a*b-2*a+2*b-c^2+2*c+1)=2*w.bottom)
    (_e2 : 3*(2*b*c-2*b+c^2-2*c*d-2*c+2*d+1)=2*w.right)
    (_e3 : 3*(2*c*d-2*c+d^2-4*d+2)=2*w.top)
    : cutZ010 w=true ∧ w.center+w.bottom+w.right+w.top<9 := by
  have h12 : (0:Rat)<1 := by decide
  constructor
  case right =>
    rw [← Rat.natCast_lt_natCast]
    simp only [Rat.natCast_add,Rat.natCast_ofNat]
    have hp : 0<((6*((1-d)*(-b+d))) + (6*((1-d)*(-a+c))) + (6*((-a+c)*(-b+d))) + (3*((-b+d)*(-b+d))) : Rat) := (addP (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h3 h7)) (Rat.mul_pos (by decide) (Rat.mul_pos h3 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h7 h7)))
    grind
  simp only [cutZ010,Bool.and_eq_true,and_assoc]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_⟩
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((84*((a+b+1)*(-b+d))) + (78*((-c-d+1)*(-a+c))) + (66*((-a+c)*(-b+d))) + (60*((-c-d+1)*(-b+d))) + (54*((-a+c)*(-a+c))) + (33*((-b+d)*(-b+d))) + (24*((a+b+1)*(-a+c))) + (12*((1-c)*(1-c))) + (78*((1-d)*(a+b))) + (6*((1-c)*(-a))) + (192*((a+b)*(1))) + (18*((a+1)*(-d))) : Rat) := (sharp (sharp (sharp (sharp (addP (addP (addP (addP (addP (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h4 h7)) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h7 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h4 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h1 h1))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h3) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h1) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h10 (Rat.le_of_lt h12)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h11)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add]
    have hp : 0<((9*((-c-d+1)*(-b+d))) + (9*((-b+d)*(-b+d))) + (15*((-a+c)*(-b+d))) + (9*((-b+d)*(a+b))) + (6*((1-d)*(-a))) + (3*((b+1)*(a+b))) + (3*((b+1)*(-a))) + (15*((-d)*(1))) : Rat) := (sharp (sharp (sharp (sharp (sharp (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h5 h7)) (Rat.mul_pos (by decide) (Rat.mul_pos h7 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h7) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h3) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h2) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h2) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h11 (Rat.le_of_lt h12))))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((66*((-c-d+1)*(-a+c))) + (66*((-a+c)*(-b+d))) + (414*((1-c)*(-a+c))) + (36*((1-c)*(-c-d+1))) + (30*((-c-d+1)*(-b+d))) + (240*((-a+c)*(-a+c))) + (15*((-c-d+1)*(-c-d+1))) + (15*((-b+d)*(-b+d))) + (534*((a+b+1)*(-a))) + (18*((a+1)*(-a))) + (126*((b+1)*(a+b))) : Rat) := (sharp (sharp (sharp (addP (addP (addP (addP (addP (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h5 h6)) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h1 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h1 h5))) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h5))) (Rat.mul_pos (by decide) (Rat.mul_pos h7 h7))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h4) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h2) h10)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add]
    have hp : 0<((6*((1-c)*(-a+c))) + (3*((a+b+1)*(-c-d+1))) + (3*((a+b+1)*(-b+d))) + (3*((a+b+1)*(-a+c))) + (3*((-a+c)*(-a+c))) + (12*((a+b)*(1))) : Rat) := (sharp (addP (addP (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h1 h6)) (Rat.mul_pos (by decide) (Rat.mul_pos h4 h5))) (Rat.mul_pos (by decide) (Rat.mul_pos h4 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h4 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h6))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h10 (Rat.le_of_lt h12))))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((9*((-a+c)*(-b+d))) + (75*((-c-d+1)*(-a+c))) + (66*((-c-d+1)*(-b+d))) + (57*((a+b+1)*(-b+d))) + (42*((-c-d+1)*(-c-d+1))) + (36*((-a+c)*(-a+c))) + (30*((b+1)*(-b+d))) + (3*((a+b+1)*(-c-d+1))) + (27*((-b+d)*(-b+d))) + (96*((1-d)*(a+b))) + (24*((a+1)*(-d))) + (168*((a+b)*(1))) : Rat) := (sharp (sharp (sharp (addP (addP (addP (addP (addP (addP (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7)) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h4 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h5))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h2 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h4 h5))) (Rat.mul_pos (by decide) (Rat.mul_pos h7 h7))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h3) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h11))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h10 (Rat.le_of_lt h12))))
    grind

end Branch69
