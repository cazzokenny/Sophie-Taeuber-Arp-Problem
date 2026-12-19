import Plus.Work69Bezout
import Plus.Ring65Weights
open Ring65
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def cutY000 (w : Five) : Bool :=
  w.left == 1 &&
  Nat.blt (3*w.center+3*w.bottom+4*w.right) (24) &&
  Nat.blt (4*w.bottom) (6+2*w.center) &&
  Nat.blt (4*w.center) (3+1*w.bottom+4*w.right) &&
  Nat.blt (3*w.bottom) (1*w.center+4*w.right) &&
  Nat.blt (1*w.center+2*w.right) (9)

theorem certifyY000 {h u v : Rat} {w : Five}
    (h0 : 0< h)
    (h1 : 0≤ 1-h)
    (h2 : 0< v)
    (h3 : 0≤ u-v)
    (h4 : 0< h-u-v+1)
    (h5 : 0≤ h-u)
    (h6 : 0≤ 1-u)
    (h7 : 0≤ h-v)
    (e0 : 3*(-2*h*u+2*u^2+2*u)=2*w.center)
    (e1 : 3*(-2*h*v+2*v^2+2*v)=2*w.bottom)
    (e2 : 3*(h^2+2*h-u^2-v^2)=2*w.right)
    (one : w.left=1)
    : cutY000 w=true := by
  have h8 : (0:Rat)<1 := by decide
  simp only [cutY000,Bool.and_eq_true,and_assoc]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · exact beq_iff_eq.mpr one
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((3*((h-u-v+1)*(h-u-v+1))) + (12*((v)*(h-u-v+1))) + (6*((u-v)*(1-u))) + (6*((1-h)*(1-u))) + (3*((u-v)*(h-u-v+1))) + (24*((1-h)*(1))) + (15*((1-h)*(h-u-v+1))) : Rat) := (sharp (sharp (sharp (sharp (sharp (addP (Rat.mul_pos (by decide) (Rat.mul_pos h4 h4)) (Rat.mul_pos (by decide) (Rat.mul_pos h2 h4))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h3 h6))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h1 h6))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h3 (Rat.le_of_lt h4)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h1 (Rat.le_of_lt h8)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h1 (Rat.le_of_lt h4))))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((3*((h-u-v+1)*(h-u-v+1))) + (12*((v)*(h-u-v+1))) + (9*((u-v)*(u-v))) + (6*((1-h)*(h-u-v+1))) + (3*((1-h)*(1-h))) + (24*((v)*(u-v))) + (12*((u-v)*(1))) + (12*((1-h)*(u-v))) : Rat) := (sharp (sharp (sharp (sharp (sharp (sharp (addP (Rat.mul_pos (by decide) (Rat.mul_pos h4 h4)) (Rat.mul_pos (by decide) (Rat.mul_pos h2 h4))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h3 h3))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h1 (Rat.le_of_lt h4)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h1 h1))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h2) h3))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h3 (Rat.le_of_lt h8)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h1 h3)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((6*((h-u-v+1)*(h-u-v+1))) + (12*((v)*(h-u-v+1))) + (6*((v)*(1-u))) + (6*((h)*(h-u))) + (42*((u-v)*(h-u))) + (36*((v)*(h-u))) + (12*((h-u)*(1))) : Rat) := (sharp (sharp (sharp (sharp (sharp (addP (Rat.mul_pos (by decide) (Rat.mul_pos h4 h4)) (Rat.mul_pos (by decide) (Rat.mul_pos h2 h4))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h2) h6))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h5))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h3 h5))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h2) h5))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h5 (Rat.le_of_lt h8))))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((12*((h)*(h-u-v+1))) + (6*((u-v)*(h-u-v+1))) + (36*((v)*(h-v))) + (12*((h-v)*(1))) : Rat) := (sharp (sharp (sharp (Rat.mul_pos (by decide) (Rat.mul_pos h0 h4)) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h3 (Rat.le_of_lt h4)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h2) h7))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h7 (Rat.le_of_lt h8))))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((6*((v)*(v))) + (6*((1-h)*(v))) + (6*((1-h)*(h-u-v+1))) + (12*((1-h)*(1))) : Rat) := (sharp (sharp (sharp (Rat.mul_pos (by decide) (Rat.mul_pos h2 h2)) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h1 (Rat.le_of_lt h2)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h1 (Rat.le_of_lt h4)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h1 (Rat.le_of_lt h8))))
    grind

end Branch69
