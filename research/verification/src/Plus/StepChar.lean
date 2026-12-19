import Plus.StepSigns
open Poly
namespace Gaps05
set_option maxHeartbeats 1100000
variable {p : Nat} {d a b : Int}
theorem congrPow (h : (p:Int)∣a-b) (n : Nat) : (p:Int) ∣ a^n-b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ,Int.pow_succ];exact multi ih h

theorem absSign (r : Nat) (d : Int) : sign r d=1 ∨ sign r d= -1 := by
  have u : ∀ (x y : Int), (x=1 ∨ x= -1) → (y=1 ∨ y= -1) →
      x*y=1 ∨ x*y= -1 := by
    rintro _ _ (rfl|rfl) (rfl|rfl) <;> decide
  unfold sign
  refine u _ _ (u _ _ ?_ ?_) ?_ <;> simp only [minus,two,three] <;> split <;>
    (try split) <;> decide

theorem readSign (hp : IsPrime p) (lp : 11≤p) (ha : ¬(p:Int)∣a)
    (hd : d∈classes) {v : Int} (e : a=d*v^2) :
    (p:Int) ∣ a^(p/2)-sign (p%24) d := by
  have hv : ¬(p:Int)∣v := by
    intro m
    rw [e,show v^2=v*v by grind] at ha
    exact ha (Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_right m))
  rw [e,Int.mul_pow]
  simpa only [Int.mul_one] using multi (symbol hp lp hd) (fermat hp (unitLaws hp lp).1 v hv)

theorem sameSign {d' : Int} (lp : 11≤p)
    (h : (p:Int)∣a-b)
    (x : (p:Int) ∣ a^(p/2)-sign (p%24) d)
    (y : (p:Int) ∣ b^(p/2)-sign (p%24) d') :
    sign (p%24) d=sign (p%24) d' := by
  have z : (p:Int) ∣ sign (p%24) d-sign (p%24) d' :=
    Zig.viaD (Int.dvd_sub (congrPow h (p/2)) (Int.dvd_sub x y)) (by grind)
  have := absSign (p%24) d
  have := absSign (p%24) d'
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs z (by omega)
  omega
end Gaps05
