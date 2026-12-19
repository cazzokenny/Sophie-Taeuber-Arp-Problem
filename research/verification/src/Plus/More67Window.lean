import Plus.More67Weight
import Plus.More67Factor

/-! Quantitative contradiction on every band. Constants are integer exponents.
The margin test is affine in the number of shortenings. -/
namespace More67
set_option maxHeartbeats 1400000
variable {N M c t x u v F o lo hi top bot w z : Nat}

theorem between (a : margin w z lo=true) (b : margin w z hi=true) (l : lo≤t) (h : t≤hi) :
    26240+4*z*t < 509*t+384*w := by
  simp only [margin,Nat.blt_eq] at a b
  by_cases f : 4*z≤509
  · have g := Nat.mul_le_mul_right (t-lo) f
    rw [Nat.mul_sub,Nat.mul_sub] at g
    omega
  have g := Nat.mul_le_mul_right (hi-t) (Nat.le_of_not_ge f)
  have mono := Nat.mul_le_mul_left (4*z) h
  rw [Nat.mul_sub,Nat.mul_sub] at g
  omega

variable (R : Risk N c t x u v F o)
include R

theorem Risk.scoreBound (g : Earn x top w) (h : choose N t ^ 32 ≤ 2^z) :
    509*t+384*w ≤ 26240+4*z := by
  obtain ⟨d,dv,dl,co,_⟩ := g
  have two := R.two
  have both := (co.symm.pow_left (strength t)).mul_dvd_of_dvd_of_dvd two
    (Nat.dvd_mul_left_of_dvd dv 16)
  have p : 2^(strength t+w) ≤ 16*x := by
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_left _ dl)
      (Nat.le_of_dvd (Nat.mul_pos (by decide) R.positive) both)
  have m : 2^((strength t+w)*3) ≤ 2^(184+2*t)*choose N t := by
    rw [Nat.pow_mul]
    apply Nat.le_trans (Nat.pow_le_pow_left p 3)
    rw [Nat.mul_pow]
    apply Nat.le_trans (Nat.mul_le_mul_left _ R.cube)
    rw [show (16:Nat)^3=2^12 by decide,show (4:Nat)^t=2^(2*t) by rw [Nat.pow_mul],
      ←Nat.mul_assoc,←Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add]
    exact Nat.le_refl _
  have d : 2^((strength t+w)*3*32) ≤ 2^((184+2*t)*32+z) := by
    rw [Nat.pow_mul 2 ((strength t+w)*3),Nat.pow_add,Nat.pow_mul 2 (184+2*t)]
    apply Nat.le_trans (Nat.pow_le_pow_left m 32)
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ h
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp d
  have := strengthLower t
  omega

theorem Risk.final (large : 26240+128*(M+1)<509*t) (b : N≤M+1) : False := by
  have p : choose N t ^ 32 ≤ 2^(N*32) := by
    rw [Nat.pow_mul];exact Nat.pow_le_pow_left (chooseBound _ _) _
  have := R.scoreBound (emptyEarn x 1) p
  omega

theorem Risk.close {qs : List Lot} {bs : List Band} (small : M≤N) (big : N≤M+1)
    (ok : approved M c bot top qs=true) (a : passes M qs lo bs=true)
    (l : lo≤t) (tp : 0<t) : False := by
  induction bs generalizing lo with
  | nil =>
    rw [passes,Nat.blt_eq] at a
    exact R.final (by omega) big
  | cons y ys ih =>
    obtain ⟨hi,bits⟩ := y
    simp only [passes,Bool.and_eq_true,Nat.ble_eq] at a
    by_cases d : t≤hi
    · have g := between a.1.1.2 a.1.2 l d
      rw [Nat.mul_assoc 4 bits t] at g
      have j : (4*N)^32 ≤ lo^32*2^bits :=
        Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ big) _) a.1.1.1
      have v := R.scoreBound (R.total small big l d ok) (localChoose l j tp)
      omega
    exact ih a.2 (by omega)

def Closed (M c : Nat) :=
  ∀ N t x u v F o,M≤N → N≤M+1 → 192≤t → ¬Risk N c t x u v F o

omit R in
theorem certified {qs : List Lot} {bs : List Band}
    (ok : approved M c bot top qs=true) (a : passes M qs 192 bs=true) :
    Closed M c :=
  fun _ _ _ _ _ _ _ h g z r => r.close h g ok a z (by omega)
end More67
