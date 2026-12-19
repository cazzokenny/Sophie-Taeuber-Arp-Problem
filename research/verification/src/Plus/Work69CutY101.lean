import Plus.Work69Bezout
import Plus.Ring65Weights
open Ring65
namespace Branch69
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def cutY101 (w : Five) : Bool :=
  w.left == 1 &&
  Nat.blt (2*w.center+4*w.right) (9+1*w.bottom) &&
  Nat.blt (6*w.bottom) (3+5*w.center+4*w.right) &&
  Nat.blt (1*w.right) (1*w.bottom) &&
  Nat.blt (1*w.center+1*w.bottom) (6)

theorem certifyY101 {h u v : Rat} {w : Five}
    (h0 : 0< h)
    (h1 : 0≤ 1-h)
    (h2 : 0< v)
    (h3 : 0≤ u-v)
    (h4 : 0< h-u-v+1)
    (h5 : 0≤ -h+u)
    (h6 : 0≤ 1-u)
    (h7 : 0≤ -h+v)
    (e0 : 3*(-h^2+u^2+2*u)=2*w.center)
    (e1 : 3*(-h^2+v^2+2*v)=2*w.bottom)
    (e2 : 3*(3*h^2-2*h*u-2*h*v+2*h)=2*w.right)
    (one : w.left=1)
    : cutY101 w=true := by
  have h8 : (0:Rat)<1 := by decide
  simp only [cutY101,Bool.and_eq_true,and_assoc]
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_⟩
  · exact beq_iff_eq.mpr one
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((6*((v)*(h-u-v+1))) + (18*((h-u-v+1)*(h-u-v+1))) + (9*((h-u-v+1)*(-h+v))) + (3*((v)*(-h+u))) + (3*((h)*(-h+u))) + (27*((-h+v)*(1))) + (24*((h-u-v+1)*(-h+u))) + (15*((h)*(-h+v))) : Rat) := (sharp (sharp (sharp (sharp (sharp (sharp (addP (Rat.mul_pos (by decide) (Rat.mul_pos h2 h4)) (Rat.mul_pos (by decide) (Rat.mul_pos h4 h4))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h4) h7))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h2) h5))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h5))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h7 (Rat.le_of_lt h8)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h4) h5))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h7)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add,Rat.natCast_mul]
    have hp : 0<((6*((h-u-v+1)*(h-u-v+1))) + (18*((v)*(h-u-v+1))) + (12*((h)*(h-u-v+1))) + (12*((h)*(h))) + (9*((-h+u)*(-h+u))) + (6*((v)*(u-v))) + (42*((u-v)*(1))) + (18*((h)*(u-v))) : Rat) := (sharp (sharp (sharp (sharp (addP (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h4 h4)) (Rat.mul_pos (by decide) (Rat.mul_pos h2 h4))) (Rat.mul_pos (by decide) (Rat.mul_pos h0 h4))) (Rat.mul_pos (by decide) (Rat.mul_pos h0 h0))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h5 h5))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h2) h3))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h3 (Rat.le_of_lt h8)))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h3)))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp
    have hp : 0<((3*((v)*(v))) + (6*((h)*(-h+v))) + (6*((h)*(-h+u))) + (6*((-h+v)*(1))) : Rat) := (sharp (sharp (sharp (Rat.mul_pos (by decide) (Rat.mul_pos h2 h2)) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h7))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt h0) h5))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h7 (Rat.le_of_lt h8))))
    grind
  · rw [Nat.blt_eq,← Rat.natCast_lt_natCast]
    simp [Rat.natCast_add]
    have hp : 0<((6*((v)*(h-u-v+1))) + (6*((h-u-v+1)*(1))) + (3*((h-u-v+1)*(h-u-v+1))) + (6*((-h+u)*(1-u))) + (3*((1-h)*(1-h))) : Rat) := (sharp (sharp (addP (addP (Rat.mul_pos (by decide) (Rat.mul_pos h2 h4)) (Rat.mul_pos (by decide) (Rat.mul_pos h4 h8))) (Rat.mul_pos (by decide) (Rat.mul_pos h4 h4))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h5 h6))) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg h1 h1)))
    grind

end Branch69
