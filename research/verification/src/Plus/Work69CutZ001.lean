import Plus.Work69Bezout
import Plus.Ring65Weights
open Ring65
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def cutZ001 (w : Five) : Bool :=
  Nat.blt (2*w.right+2*w.top) (3+1*w.center+2*w.bottom) &&
  Nat.blt (3*w.center) (3+2*w.bottom+2*w.right) &&
  Nat.blt (4*w.center+2*w.bottom+2*w.right+1*w.top) (21) &&
  Nat.blt (2*w.right+1*w.top) (3+2*w.bottom) &&
  Nat.blt (1*w.center+1*w.bottom+3*w.top) (12+1*w.right) &&
  Nat.blt (1*w.center+1*w.top) (2*w.bottom+2*w.right) &&
  Nat.blt (6*w.center) (8*w.bottom+3*w.right+1*w.top)

theorem certifyZ001 {a b c d : Rat} {w : Five}
    (h0 : 0< a+1)
    (h1 : 0< 1-c)
    (h2 : 0< b+1)
    (h3 : 0< 1-d)
    (h4 : 0< a+b+1)
    (h5 : 0< -c-d+1)
    (h6 : 0< -a+c)
    (h7 : 0< -b+d)
    (h8 : 0≤ b+c)
    (h9 : 0≤ -a)
    (h10 : 0≤ -a-b)
    (h11 : 0≤ d)
    (e0 : 3*(2*a^2+2*a*b+4*a+2*b+2)=2*w.center)
    (e1 : 3*(-a^2-2*a*b-2*a+2*b-c^2+2*c+1)=2*w.bottom)
    (e2 : 3*(2*b*c-2*b+c^2-2*c*d-2*c-d^2+2*d+1)=2*w.right)
    (e3 : 3*(2*c*d-2*c+2*d^2-4*d+2)=2*w.top)
    : cutZ001 w=true ∧ w.center+w.bottom+w.right+w.top<9 := by
  have h12 : (0:Rat)<1 := by decide
  constructor
  case right =>
    rw [← Rat.natCast_lt_natCast]
    simp only [Rat.natCast_add,Rat.natCast_ofNat]
    have hp : 0<((6*((1-d)*(-b+d))) + (3*((a+1)*(-a+c))) + (3*((1-d)*(-a+c))) + (3*((-b+d)*(-b+d))) + (3*((-a+c)*(-b+d))) + (3*((b+c)*(-a-b))) : Rat) := (sharp (addP (addP (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h3 h7)) (Rat.mul_pos (by decide) (Rat.mul_pos h0 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h3 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h7 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h8 h10)))
    grind
  simp only [cutZ001,Bool.and_eq_true,and_assoc]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((6*((a+1)*(-b+d))) + (6*((1-d)*(d))) + (6*((-a)*(d))) + (24*((b+c)*(1))) + (12*((1-c)*(b+c))) : Rat) := (sharp (sharp (sharp (sharp (Rat.mul_pos (by decide) (Rat.mul_pos h0 h7)) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h3) h11))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h9 h11))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h8 (Rat.le_of_lt h12)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h1) h8)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((6*((-b+d)*(-b+d))) + (12*((-c-d+1)*(-b+d))) + (6*((b+1)*(-a-b))) + (24*((a+b+1)*(-a))) + (18*((-a)*(1))) : Rat) := (sharp (sharp (sharp (addP (Rat.mul_pos (by decide) (Rat.mul_pos h7 h7)) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h7))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h2) h10))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h4) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h9 (Rat.le_of_lt h12))))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((6*((-c-d+1)*(-a+c))) + (6*((-a+c)*(-a+c))) + (12*((-a+c)*(-b+d))) + (6*((-c-d+1)*(-a))) + (24*((a+1)*(-a-b))) : Rat) := (sharp (sharp (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h5 h6)) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h5) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h10)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((6*((a+b+1)*(-a+c))) + (6*((-a+c)*(-b+d))) + (6*((-c-d+1)*(-a))) + (12*((b+c)*(1))) + (12*((b+c)*(-a))) + (12*((1-c)*(b+c))) : Rat) := (sharp (sharp (sharp (sharp (addP (Rat.mul_pos (by decide) (Rat.mul_pos h4 h6)) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h5) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h8 (Rat.le_of_lt h12)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h8 h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h1) h8)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((9*((-b+d)*(-b+d))) + (6*((b+1)*(-b+d))) + (6*((a+b+1)*(-b+d))) + (6*((a+1)*(-a+c))) + (6*((-c-d+1)*(-b+d))) + (6*((-a+c)*(-b+d))) + (3*((-a+c)*(-a+c))) + (3*((b+c)*(b+c))) + (24*((-c-d+1)*(d))) : Rat) := (sharp (sharp (addP (addP (addP (addP (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h7 h7)) (Rat.mul_pos (by decide) (Rat.mul_pos h2 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h4 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h0 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h6 h6))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h8 h8))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h5) h11)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((6*((b+1)*(-a+c))) + (6*((1-c)*(-b+d))) + (6*((d)*(1))) + (6*((b+1)*(-a))) + (6*((a+b+1)*(-a))) + (6*((a+1)*(-a))) + (12*((-c-d+1)*(d))) : Rat) := (sharp (sharp (sharp (sharp (sharp (addP (Rat.mul_pos (by decide) (Rat.mul_pos h2 h6)) (Rat.mul_pos (by decide) (Rat.mul_pos h1 h7))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h11 (Rat.le_of_lt h12)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h2) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h4) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h5) h11)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((6*((1-c)*(-b+d))) + (3*((a+b+1)*(-c-d+1))) + (3*((-c-d+1)*(-b+d))) + (3*((-c-d+1)*(-a+c))) + (12*((b+1)*(-a+c))) + (12*((1-c)*(-a+c))) + (36*((b+1)*(-a))) + (36*((a+1)*(-a))) + (24*((a+b+1)*(-a))) + (12*((b+c)*(-a))) : Rat) := (sharp (sharp (sharp (sharp (addP (addP (addP (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h1 h7)) (Rat.mul_pos (by decide) (Rat.mul_pos h4 h5))) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h7))) (Rat.mul_pos (by decide) (Rat.mul_pos h5 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h2 h6))) (Rat.mul_pos (by decide) (Rat.mul_pos h1 h6))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h2) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h4) h9))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h8 h9)))
    grind

end Branch69
