import Plus.TrapPeel
import Plus.PrimeP
open Poly
namespace Narrow
set_option maxHeartbeats 1600000

variable {p : Nat} {n k i v : Int}

theorem unit (hp : IsPrime p) (l : 0<n) (w : n<p) :
    (n^2).natAbs.Coprime (p:Int).natAbs := by
  rw [Int.natAbs_pow,Int.natAbs_natCast]
  exact ((Trap.primeUnit hp (show 0<n.natAbs by omega) (by omega)).pow_right 2).symm

theorem tiny (l : 11≤p) (a : 0<n) (b : n≤10) : ¬ (p:Int)∣n := by
  intro h;have := Int.le_of_dvd a h;omega

theorem sq3 (x : Int) : (3∣x ∧ x^2%3=0) ∨ (¬3∣x ∧ x^2%3=1) := by
  rw [show x^2=x*x by grind,Int.mul_emod]
  rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with h|h|h <;> rw [h] <;> omega

theorem mul3 (x y : Int) : 3∣x*y → 3∣x ∨ 3∣y := by
  intro h
  have v : x*y%3=0 := by omega
  rw [Int.mul_emod] at v
  rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with t|t|t <;>
    rcases (show y%3=0 ∨ y%3=1 ∨ y%3=2 by omega) with s|s|s <;>
    rw [t,s] at v <;> omega

theorem prime23 (hp : IsPrime p) (lp : 11≤p) : ¬2∣(p:Int) ∧ ¬3∣(p:Int) := by
  constructor
  · exact fun h => hp.2 2 (by decide) (by omega) (Nat.dvd_iff_mod_eq_zero.mp (Int.natCast_dvd_natCast.mp h))
  · exact fun h => hp.2 3 (by decide) (by omega) (Nat.dvd_iff_mod_eq_zero.mp (Int.natCast_dvd_natCast.mp h))

theorem between (h : 0<i) (g : i<k) (w : 3*k<n) (t : n<p)
    (e : (p:Int)*(9*k^2-v^2)=n^2*(v-3*k+6*i)) : -3*k-n<v ∧ v<3*k := by
  have l : 0<n := by omega
  have P : 0<(p:Int) := by omega
  have u := Int.mul_pos l l
  have y := Int.mul_pos h (show 0<n^2 by grind)
  have b := Int.mul_lt_mul_of_pos_right t l
  have f : (3*k-v)*(n^2+p*(3*k+v))=6*i*n^2 := by grind
  constructor
  · by_cases m : v≤ -3*k-n
    · have d := Int.mul_le_mul_of_nonneg_left (show 3*k+v≤ -n by omega) (show 0≤(p:Int) by omega)
      have a := Int.mul_nonneg (show 0≤3*k-v by omega) (show 0≤ -(n^2+p*(3*k+v)) by grind)
      grind
    omega
  · by_cases m : 3*k≤v
    · have d := Int.mul_pos P (show 0<3*k+v by omega)
      have a := Int.mul_nonneg (show 0≤v-3*k by omega) (show 0≤n^2+p*(3*k+v) by grind)
      grind
    omega
end Narrow
