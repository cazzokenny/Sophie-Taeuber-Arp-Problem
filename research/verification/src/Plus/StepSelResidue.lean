import Plus.StepLawCriterion
open Poly Local05
namespace Sel05
set_option maxHeartbeats 800000
class Place (q : Nat) : Prop where
  prime : IsPrime q
variable {q n m : Nat} {x y z t : Int}
def M (q n : Nat) := (q:Int)^n
def Cong (q n : Nat) (x y : Int) := M q n ∣ x-y

theorem Cong.refl (q n : Nat) (x : Int) : Cong q n x x := by simp [Cong]
theorem Cong.symm (a : Cong q n x y) : Cong q n y x :=
  Zig.viaD (Int.dvd_neg.mpr a) (by grind)
theorem Cong.trans (a : Cong q n x y) (b : Cong q n y z) : Cong q n x z :=
  Zig.viaD (Int.dvd_add a b) (by grind)
theorem Cong.add (a : Cong q n x y) (b : Cong q n z t) : Cong q n (x+z) (y+t) :=
  Zig.viaD (Int.dvd_add a b) (by grind)
theorem Cong.neg (a : Cong q n x y) : Cong q n (-x) (-y) :=
  Zig.viaD a.symm (by grind)
theorem Cong.mul (a : Cong q n x y) (b : Cong q n z t) : Cong q n (x*z) (y*t) :=
  Zig.viaD (Int.dvd_add (Int.dvd_mul_of_dvd_left (c:=z) a)
    (Int.dvd_mul_of_dvd_right (b:=y) b)) (by grind)
theorem Cong.sq (a : Cong q n x y) : Cong q n (x^2) (y^2) := by
  rw [show x^2=x*x by grind,show y^2=y*y by grind];exact a.mul a
theorem Cong.down (a : Cong q n x y) (l : m≤n) : Cong q m x y :=
  Int.dvd_trans (powerDiv _ l) a
theorem wrap (q n : Nat) (x : Int) : Cong q n (x%M q n) x :=
  ⟨-(x/M q n),by have := Int.emod_add_mul_ediv x (M q n);grind⟩
theorem Cong.modEq (a : Cong q n x y) : x%M q n=y%M q n :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp a)

theorem big (q : Nat) [Place q] (n : Nat) : (n:Int)<M q n := by
  have p := (Place.prime (q:=q)).1
  induction n with
  | zero => simp [M]
  | succ n ih =>
    change (n:Int)<(q:Int)^n at ih
    rw [M,Int.pow_succ,Int.natCast_add,Int.natCast_one]
    have := Int.mul_le_mul_of_nonneg_left (by omega : (2:Int)≤q) (by omega : 0≤(q:Int)^n)
    omega

theorem sep [Place q] (a : ∀ k,Cong q k x y) : x=y := by
  have z := big q (x-y).natAbs
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (a (x-y).natAbs) (by omega)
  omega
end Sel05
