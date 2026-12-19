import Plus.EqualMixed
open Mixed
namespace Screen
set_option maxHeartbeats 1400000

/-- The necessary inequality for any certified lower rounding of the square
root. No actual root, square-root procedure or rounding algorithm is needed. -/
theorem tangent {p q b : Six Rat} {T U : Rat} (l : sides (C p)) (r : sides (C q))
    (w : below q b) (a : 0<area p) (v : 0<area q) (f : 0<U)
    (d : T^2≤U^2*area p*area q) :
    T ≤ U*dot (C p) b := by
  let x := sum q
  let y := sum p
  have h : 0<x := perimeter r v
  have j : 0<y := perimeter l a
  have g : 0<x*y := Rat.mul_pos h j
  have k : x^2*area p+y^2*area q≤2*x*y*form p q := key p q
  have e := Rat.mul_le_mul_of_nonneg_left k (Rat.le_of_lt f)
  have z : form p q≤dot (C p) b := monotone l w
  have t := Rat.mul_le_mul_of_nonneg_left z (Rat.le_of_lt f)
  have m := Lean.Grind.OrderedRing.sq_nonneg (a:=U*x*area p-y*T)
  have n := Rat.mul_le_mul_of_nonneg_left d (Lean.Grind.OrderedRing.sq_nonneg (a:=y))
  by_cases s : T≤U*dot (C p) b
  · exact s
  have i := Rat.mul_lt_mul_of_pos_left (show U*form p q<T by grind) g
  have c : U*(x^2*area p+y^2*area q)<2*x*y*T := by grind
  have := Rat.mul_lt_mul_of_pos_left c (Rat.mul_pos f a)
  grind

theorem row504 {p q b : Six Rat} {T U W : Rat} (l : sides (C p)) (r : sides (C q))
    (w : below q b) (a : 0<area p) (v : 0<area q) (f : 0<U)
    (c : 3*area q=2*W) (d : 3*T^2≤2*W*area p*U^2) :
    0≤U*dot (C p) b-T := by
  have g : T^2≤U^2*area p*area q := by
    rw [←c] at d;grind
  have := tangent l r w a v f g;grind

theorem rowSmall {p q b : Six Rat} {T U K : Rat} (l : sides (C p)) (r : sides (C q))
    (w : below q b) (a : 0<area p) (v : 0<area q) (f : 0<U)
    (k : 0<K) (c : K*area q=6) (d : K*T^2≤6*area p*U^2) :
    0≤U*dot (C p) b-T := by
  have g : T^2≤U^2*area p*area q := by
    rw [←c] at d
    by_cases j : T^2≤U^2*area p*area q
    · exact j
    have := Rat.mul_lt_mul_of_pos_left (show U^2*area p*area q<T^2 by grind) k;grind
  have := tangent l r w a v f g;grind
#print axioms row504
#print axioms rowSmall
end Screen
