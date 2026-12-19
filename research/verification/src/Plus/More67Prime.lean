import Plus.More67Square
import Plus.StepWaves
namespace More67
open Poly Narrow
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {a b q r w n : Nat}

def fac : Nat → Nat
  | 0 => 1
  | n+1 => fac n*(n+1)

theorem facPos (m : Nat) : 0<fac m := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m ih => exact Nat.mul_pos ih (by omega)

theorem facHit (l : 0<a) (h : a≤n) : a∣fac n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fac]
    by_cases v : a≤n
    · exact Nat.dvd_mul_right_of_dvd (ih v) _
    rw [show a=n+1 by omega];exact Nat.dvd_mul_left _ _

def bigPrime (q : Nat) : Bool :=
  Nat.blt 1301 q && Nat.blt q 1695204 && (Nat.gcd q (fac 1301)==1)

theorem bigPrime_ok (h : bigPrime q=true) : IsPrime q := by
  simp only [bigPrime,Bool.and_eq_true,Nat.blt_eq,beq_iff_eq] at h
  have large {d : Nat} (l : 1<d) (m : d∣q) : 1301<d := by
    by_cases z : d≤1301
    · have b := Nat.dvd_gcd m (facHit (by omega) z)
      rw [h.2] at b
      have := Nat.eq_one_of_dvd_one b;omega
    omega
  refine ⟨by omega,?_⟩
  intro d f g e
  have v := Nat.dvd_of_mod_eq_zero e
  have t := large f v
  obtain ⟨c,rfl⟩ := v
  have l : 1<c := by
    by_cases u : c≤1
    · have := Nat.mul_le_mul_left d u;omega
    omega
  have u := large l (Nat.dvd_mul_left c d)
  have := Nat.mul_le_mul t u
  omega

def nonSq (q x : Nat) : Bool := !(Thin.Cert.fast q x 21 (q/2)==1)

theorem fermatMod (p : IsPrime q) (odd : q%2=1) (r : Nat) (h : ¬q∣r) :
    (r^2)^(q/2)%q=1 := by
  have d := Gaps05.fermat p odd (r:Int) (fun d => h (Int.ofNat_dvd.mp d))
  have g := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd d)
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_pow,Int.natCast_pow,g,Int.emod_eq_of_lt (by decide)
    (by have := p.1;omega),Int.natCast_one]

theorem noSq (p : IsPrime q) (odd : q%2=1) (hi : q<2000000) (h : nonSq q a=true)
    (unit : ¬q∣r) (eq : a*w^2%q=r^2%q) : False := by
  have uw : ¬q∣w := by
    intro d
    have k := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd
      (Nat.dvd_mul_right_of_dvd d w) a)
    rw [←Nat.pow_two,eq] at k
    exact unit (by simpa only [Nat.pow_two] using
      (show q∣r from (splitPrime p (show q∣r*r by rw [←Nat.pow_two];exact Nat.dvd_of_mod_eq_zero k)).elim id id))
  have e : a^(q/2)%q=1 := by
    calc
      _ = (a*w^2)^(q/2)%q := by
        rw [Nat.mul_pow,Nat.mul_mod,fermatMod p odd w uw,Nat.mul_one,Nat.mod_mod]
      _ = _ := by rw [Nat.pow_mod,eq,←Nat.pow_mod,fermatMod p odd r unit]
  unfold nonSq at h
  rw [Thin.Cert.fast_ok _ _ _ _ (by omega),e] at h
  contradiction
end More67
