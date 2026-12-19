import Plus.ZigPrime
open Poly
namespace Zig
set_option maxHeartbeats 1200000
variable {q : Nat} {A : Nat → Int}
theorem viaD {x y z : Int} (u : x∣y) (e : y=z) : x∣z := e ▸ u
def rule (s : Int) (A : Nat → Int) :=
  ∀ j, s ∣ A (j+1)*(A j^2+A (j+2)^2-2*A (j+1)^2)

theorem run (hp : IsPrime q) (g : rule q A) (z : (q:Int) ∣ A 0)
    (w : ¬(q:Int) ∣ A 1) (i : Nat) (l : i<q) :
    (q:Int)∣A i^2-i*A 1^2 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 =>
      simp only [Int.natCast_zero,Int.zero_mul,Int.sub_zero]
      rw [show A 0^2=A 0*A 0 by grind];exact Int.dvd_mul_of_dvd_left z
    | 1 => simp
    | n+2 =>
      have h := ih n (by omega) (by omega)
      have k := ih (n+1) (by omega) (by omega)
      have f : ¬(q:Int)∣A (n+1) := by
        intro d
        have e := Int.dvd_sub (show (q:Int)∣A (n+1)^2 by
          rw [show A (n+1)^2=A (n+1)*A (n+1) by grind];exact Int.dvd_mul_of_dvd_left d) k
        have v := cancelSq hp w (i:=n+1) (j:=0) (by omega) (by omega) (by
          exact viaD e (by grind))
        omega
      have u := remove hp f (g n)
      have v := Int.dvd_sub (Int.dvd_add u (Int.dvd_mul_of_dvd_right (b:=2) k)) h
      exact viaD v (by grind)

theorem same (hp : IsPrime q) (g : rule q A) (z : (q:Int) ∣ A 0)
    (w : ¬(q:Int) ∣ A 1) (i j : Nat) (l : i<q) (k : j<q)
    (h : (q:Int)∣A i^2-A j^2) : i=j := by
  apply cancelSq hp w l k
  have r := Int.dvd_add (Int.dvd_sub h (run hp g z w i l)) (run hp g z w j k)
  exact viaD r (by grind)

theorem first (hp : IsPrime q) (big : 2<q) (g : rule q A) (z : (q:Int) ∣ A 0) :
    (q:Int)∣A 1 := by
  by_cases w : (q:Int) ∣ A 1
  · exact w
  let rem (a : Int) := (a%q).toNat
  have l (a : Int) : rem a<q := by
    have := Int.emod_lt_of_pos a (show (0:Int)<q by omega);unfold rem;omega
  have d (a b : Int) (e : rem a=rem b) : (q:Int)∣a^2-b^2 := by
    have ha := Int.emod_nonneg a (show (q:Int)≠0 by omega)
    have hb := Int.emod_nonneg b (show (q:Int)≠0 by omega)
    have t : (q:Int)∣a-b := Int.dvd_iff_emod_eq_zero.mpr
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by unfold rem at e;omega))
    rw [show a^2-b^2=(a-b)*(a+b) by grind]
    exact Int.dvd_mul_of_dvd_left t
  exfalso
  apply pigeon (f:=fun i => rem (A i)) (fun i _ => l _) (fun i j a b e =>
    same hp g z w i j a b (d _ _ e)) (l (-A 1))
  intro i a e
  have h := d _ _ e
  rw [show (-A 1)^2=A 1^2 by grind] at h
  have k := same hp g z w i 1 a (by omega) h
  subst i
  have t : A 1 % q=(-A 1)%q := by
    have := Int.emod_nonneg (A 1) (show (q:Int)≠0 by omega)
    have := Int.emod_nonneg (-A 1) (show (q:Int)≠0 by omega)
    change rem (A 1)=rem (-A 1) at e;unfold rem at e;omega
  have r := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp t)
  have v := remove hp w (b:=2) (by rw [show A 1*2=A 1- -A 1 by grind];exact r)
  have := Int.natAbs_dvd_natAbs.mpr v
  exact Junction.nondiv (by decide : 0<2) big this
end Zig
