import Plus.StepLawFilter
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1200000
variable {q : Nat} {a b : Int}

def chi (q : Nat) (x : Int) : Int :=
  if (q:Int)∣x then 0 else if (q:Int)∣x^(q/2)-1 then 1 else -1

theorem chiSmall (q : Nat) (x : Int) : -1≤chi q x ∧ chi q x≤1 := by
  unfold chi;split <;> (try split) <;> decide

theorem chiUnit (u : ¬(q:Int)∣a) : chi q a=1 ∨ chi q a= -1 := by
  unfold chi;rw [if_neg u];split <;> simp

theorem chiSq (u : ¬(q:Int)∣a) : chi q a*chi q a=1 := by
  rcases chiUnit u with h|h <;> rw [h] <;> decide

theorem chiZero (q : Nat) : chi q 0=0 := by simp [chi]

theorem chiPow (h : IsPrime q) (l : 2<q) (a : Int) :
    (q:Int)∣a^(q/2)-chi q a := by
  unfold chi
  split
  next u =>
    rw [Int.sub_zero]
    have t : a^1∣a^(q/2) := powerDiv _ (by omega)
    rw [Int.pow_one] at t;exact Int.dvd_trans u t
  next u =>
    split
    · assumption
    next v =>
      have g := fermat h (oddPrime h l) a u
      rw [←Int.pow_mul, Nat.mul_comm, Int.pow_mul] at g
      exact Zig.remove h v (Zig.viaD g (by grind))

theorem chiCongr (h : IsPrime q) (l : 2<q) (e : (q:Int)∣a-b) : chi q a=chi q b := by
  have v : (q:Int)∣chi q a-chi q b :=
    Zig.viaD (Int.dvd_sub (congrPow e (q/2)) (Int.dvd_sub (chiPow h l a) (chiPow h l b))) (by grind)
  have := chiSmall q a
  have := chiSmall q b
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs v (by omega)
  omega

theorem chiMul (h : IsPrime q) (l : 2<q) (a b : Int) :
    chi q (a*b)=chi q a*chi q b := by
  have g := chiPow h l (a*b)
  rw [Int.mul_pow] at g
  have z : (q:Int)∣chi q (a*b)-chi q a*chi q b :=
    Zig.viaD (Int.dvd_sub (multi (chiPow h l a) (chiPow h l b)) g) (by grind)
  have v : -1≤chi q a*chi q b ∧ chi q a*chi q b≤1 := by
    have := chiSmall q b
    have := chiSmall q a
    rcases (show chi q a=0 ∨ chi q a=1 ∨ chi q a= -1 by omega) with k|k|k <;> rw [k] <;> omega
  have := chiSmall q (a*b)
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs z (by omega)
  omega

theorem chiLift (h : IsPrime q) (l : 2<q) (u : ¬(q:Int)∣a) (v : ¬(q:Int)∣b)
    (g : chi q a=chi q b) : AllPowers q b a := by
  apply liftOdd h l v u
  rw [unitSq h v,euler h (oddPrime h l) (unitMul h u v)]
  have e := chiPow h l (a*b)
  rwa [chiMul h l,g,chiSq v] at e
end Local05
