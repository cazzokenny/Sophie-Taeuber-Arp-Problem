import Plus.Work69Bezout
import Plus.Ring65Weights
open Ring65
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def cutY110 (w : Five) : Bool :=
  w.left == 1 &&
  Nat.blt (27) (6*w.center+1*w.bottom+4*w.right) &&
  Nat.blt (2*w.center+3*w.bottom+4*w.right) (21) &&
  Nat.blt (1*w.center+3*w.bottom) (9+2*w.right)

theorem certifyY110 {h u v : Rat} {w : Five}
    (h0 : 0< h)
    (h1 : 0≤ 1-h)
    (h2 : 0< v)
    (h4 : 0< h-u-v+1)
    (h5 : 0≤ -h+u)
    (h6 : 0≤ u-1)
    (e0 : 3*(-h^2+4*u-1)=2*w.center)
    (e1 : 3*(-2*h*v+2*v^2+2*v)=2*w.bottom)
    (e2 : 3*(2*h^2-2*h*u+2*h-v^2)=2*w.right)
    (one : w.left=1)
    : cutY110 w=true := by
  have h8 : (0:Rat)<1 := by decide
  simp only [cutY110,Bool.and_eq_true,and_assoc]
  refine ⟨?_ ,?_ ,?_ ,?_⟩
  · exact beq_iff_eq.mpr one
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((6*((h-u-v+1)*(h-u-v+1))) + (12*((v)*(h-u-v+1))) + (6*((v)*(-h+u))) + (6*((h-u-v+1)*(u-1))) + (54*((u-1)*(1))) + (18*((1-h)*(u-1))) : Rat) := (sharp (sharp (sharp (sharp (addP (Rat.mul_pos (by decide) (Rat.mul_pos h4 h4)) (Rat.mul_pos (by decide) (Rat.mul_pos h2 h4))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h2) h5))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h4) h6))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h6 (Rat.le_of_lt h8)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h1 h6)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((6*((h-u-v+1)*(h-u-v+1))) + (12*((v)*(h-u-v+1))) + (6*((v)*(-h+u))) + (6*((h-u-v+1)*(-h+u))) + (6*((h)*(u-1))) + (24*((1-h)*(1))) + (18*((1-h)*(h-u-v+1))) : Rat) := (sharp (sharp (sharp (sharp (sharp (addP (Rat.mul_pos (by decide) (Rat.mul_pos h4 h4)) (Rat.mul_pos (by decide) (Rat.mul_pos h2 h4))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h2) h5))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h4) h5))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h6))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h1 (Rat.le_of_lt h8)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h1 (Rat.le_of_lt h4))))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((6*((h)*(h-u-v+1))) + (24*((v)*(h-u-v+1))) + (18*((h-u-v+1)*(1))) + (6*((1-h)*(-h+u))) + (3*((1-h)*(1-h))) + (24*((v)*(u-1))) : Rat) := (sharp (sharp (sharp (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h0 h4)) (Rat.mul_pos (by decide) (Rat.mul_pos h2 h4))) (Rat.mul_pos (by decide) (Rat.mul_pos h4 h8))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h1 h5))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h1 h1))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h2) h6)))
    grind

end Branch69
