import Plus.Work69Bezout
import Plus.Ring65Weights
open Ring65
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def cutZ101 (w : Five) : Bool :=
  Nat.blt (1*w.bottom) (1*w.center) &&
  Nat.blt (2*w.center+18*w.right+9*w.top) (54+4*w.bottom) &&
  Nat.blt (2*w.center+1*w.bottom) (9) &&
  Nat.blt (1*w.top) (1*w.bottom+1*w.right) &&
  Nat.blt (9*w.right) (4*w.center+10*w.bottom) &&
  Nat.blt (8*w.center+6*w.bottom+6*w.right+3*w.top) (51)

theorem certifyZ101 {a b c d : Rat} {w : Five}
    (h0 : 0< a+1)
    (h1 : 0< 1-c)
    (h2 : 0< b+1)
    (h3 : 0< 1-d)
    (h4 : 0< a+b+1)
    (h5 : 0< -c-d+1)
    (h6 : 0< -a+c)
    (h7 : 0< -b+d)
    (h8 : 0≤ b+c)
    (h9 : 0≤ a)
    (h10 : 0≤ -a-b)
    (h11 : 0≤ d)
    (e0 : 3*(a^2+2*a*b+4*a+2*b+2)=2*w.center)
    (e1 : 3*(-2*a*b-2*a+2*b-c^2+2*c+1)=2*w.bottom)
    (e2 : 3*(2*b*c-2*b+c^2-2*c*d-2*c-d^2+2*d+1)=2*w.right)
    (e3 : 3*(2*c*d-2*c+2*d^2-4*d+2)=2*w.top)
    : cutZ101 w=true ∧ w.center+w.bottom+w.right+w.top<9 := by
  have h12 : (0:Rat)<1 := by decide
  constructor
  case right =>
    rw [← Rat.natCast_lt_natCast]
    simp only [Rat.natCast_add,Rat.natCast_ofNat]
    have hp : 0<((6*((1-d)*(-b+d))) + (3*((a+1)*(-a+c))) + (3*((1-d)*(-a+c))) + (3*((-b+d)*(-b+d))) + (3*((-a+c)*(-b+d))) + (3*((b+c)*(-a-b))) : Rat) := (sharp (addP (addP (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h3 h7)) (Rat.mul_pos (by decide) (Rat.mul_pos h0 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h3 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h7 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h8 h10)))
    grind
  simp only [cutZ101,Bool.and_eq_true,and_assoc]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp
    have hp : 0<((3*((1-c)*(1-c))) + (3*((a+1)*(a))) + (3*((a)*(1))) + (12*((b+1)*(a))) : Rat) := (sharp (sharp (sharp (Rat.mul_pos (by decide) (Rat.mul_pos h1 h1)) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h9 (Rat.le_of_lt h12)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h2) h9)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((75*((-a+c)*(-b+d))) + (45*((a+b+1)*(-a+c))) + (33*((-a+c)*(-a+c))) + (21*((-c-d+1)*(-a+c))) + (78*((1-c)*(b+c))) + (54*((-b+d)*(a))) + (42*((b+c)*(1))) + (18*((a+1)*(a))) + (12*((a)*(-a-b))) : Rat) := (sharp (sharp (sharp (sharp (sharp (addP (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7)) (Rat.mul_pos (by decide) (Rat.mul_pos h4 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h6))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h1) h8))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h7) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h8 (Rat.le_of_lt h12)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h9 h10)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((3*((1-c)*(1-c))) + (6*((a+1)*(-a-b))) + (12*((-a-b)*(1))) : Rat) := (sharp (sharp (Rat.mul_pos (by decide) (Rat.mul_pos h1 h1)) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h10 (Rat.le_of_lt h12))))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add]
    have hp : 0<((6*((b+1)*(-a+c))) + (9*((-c-d+1)*(d))) + (6*((d)*(1))) + (3*((1-c)*(d))) : Rat) := (sharp (sharp (sharp (Rat.mul_pos (by decide) (Rat.mul_pos h2 h6)) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h5) h11))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h11 (Rat.le_of_lt h12)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h1) h11)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((30*((b+1)*(-a+c))) + (27*((-c-d+1)*(-c-d+1))) + (84*((1-c)*(b+c))) + (6*((a)*(-a-b))) + (54*((b+c)*(1))) + (18*((a+1)*(a))) : Rat) := (sharp (sharp (sharp (sharp (addP (Rat.mul_pos (by decide) (Rat.mul_pos h2 h6)) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h5))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h1) h8))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h9 h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h8 (Rat.le_of_lt h12)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h9)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((36*((-a+c)*(-b+d))) + (18*((-c-d+1)*(-a+c))) + (18*((-a+c)*(-a+c))) + (6*((a+1)*(a))) + (48*((a+1)*(-a-b))) + (18*((b+c)*(a))) + (18*((-b+d)*(a))) : Rat) := (sharp (sharp (sharp (sharp (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7)) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h6))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h8 h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h7) h9)))
    grind

end Branch69
