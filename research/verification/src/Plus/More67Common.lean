import Plus.More67Apex
namespace More67
open Narrow
set_option maxHeartbeats 1400000
variable {a b k j u v D E r s t : Nat}

theorem commonMul (a b k : Nat) : Nat.gcd (a*b) k ∣ Nat.gcd a k * Nat.gcd b k := by
  obtain ⟨x,y,h,g,e⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_left (a*b) k)
  have d := Nat.gcd_dvd_right (a*b) k
  rw [←e] at d ⊢
  exact Nat.mul_dvd_mul (Nat.dvd_gcd h (Nat.dvd_trans (Nat.dvd_mul_right _ _) d))
    (Nat.dvd_gcd g (Nat.dvd_trans (Nat.dvd_mul_left _ _) d))

theorem commonScale (a b k : Nat) (d : a∣k*b) : a∣k*Nat.gcd a b := by
  rw [←Nat.gcd_mul_left]
  exact Nat.dvd_gcd (Nat.dvd_mul_left _ _) d

theorem commonRight (a b k : Nat) : Nat.gcd k (a*b) ∣ Nat.gcd k a * Nat.gcd k b := by
  rw [Nat.gcd_comm k _,Nat.gcd_comm k _,Nat.gcd_comm k _]
  exact commonMul _ _ _

def cancellation := 1*(2*prime)*(24*(24*prime))

variable (R : Apex a b k j u v D E)
include R

theorem Apex.second : E+24*u^2=(j+1)*prime*v^2 := by
  rw [R.step,show D+prime*v^2+24*u^2=(D+24*u^2)+prime*v^2 by omega,R.first]
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]

theorem Apex.ud : Nat.gcd u D∣2*prime := by
  have h := Nat.gcd_dvd_left u D
  have m : Nat.gcd u D ∣ j*prime*v^2 := by
    rw [←R.first,Nat.pow_two]
    exact Nat.dvd_add (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd h _) _)
  have g := Nat.dvd_gcd (Nat.dvd_mul_left_of_dvd h (j*prime)) m
  rw [Nat.gcd_mul_left,(R.cop.pow_right 2).gcd_eq_one,Nat.mul_one] at g
  have z := R.index
  apply Nat.dvd_trans g
  rcases (show j=1 ∨ j=2 by omega) with rfl|rfl
  · rw [Nat.one_mul];exact Nat.dvd_mul_left _ _
  exact Nat.dvd_refl _

theorem Apex.ev : Nat.gcd E v∣24 := by
  have h := Nat.gcd_dvd_right E v
  have m : Nat.gcd E v ∣ 24*u^2 := (Nat.dvd_add_iff_right (Nat.gcd_dvd_left E v)).mpr
    (by rw [R.second,Nat.pow_two];exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd h _) _)
  have g := Nat.dvd_gcd (Nat.dvd_mul_left_of_dvd h 24) m
  rw [Nat.gcd_mul_left,(R.cop.symm.pow_right 2).gcd_eq_one,Nat.mul_one] at g
  exact g

theorem Apex.ed : Nat.gcd E D ∣ 24*prime := by
  have m : Nat.gcd E D ∣ prime*v^2 :=
    (Nat.dvd_add_iff_right (Nat.gcd_dvd_right E D)).mpr (by rw [←R.step];exact Nat.gcd_dvd_left _ _)
  have n : Nat.gcd E D ∣ 24*u^2 :=
    (Nat.dvd_add_iff_right (Nat.gcd_dvd_right E D)).mpr
      (by rw [R.first,Nat.mul_assoc];exact Nat.dvd_mul_left_of_dvd m _)
  have g := Nat.dvd_gcd (Nat.dvd_mul_left_of_dvd n prime) (Nat.dvd_mul_left_of_dvd m 24)
  rw [←Nat.mul_assoc,Nat.mul_comm prime 24,←Nat.mul_assoc,Nat.gcd_mul_left,
    ((R.cop.pow_left 2).pow_right 2).gcd_eq_one,Nat.mul_one] at g
  exact g

theorem Apex.loss : Nat.gcd (u*E) (v*D) ∣ cancellation := by
  exact Nat.dvd_trans (commonMul _ _ _) (Nat.mul_dvd_mul
    (Nat.dvd_trans (commonRight _ _ _) (Nat.mul_dvd_mul (show Nat.gcd u v ∣ 1 by rw [R.cop.gcd_eq_one];exact Nat.dvd_refl _) R.ud))
    (Nat.dvd_trans (commonRight _ _ _) (Nat.mul_dvd_mul R.ev R.ed)))

theorem Apex.transfer {a' b' : Nat} (pa : 0<a) (eq : a*b'=a'*b) :
    a'*(v*D)=b'*(u*E) := by
  apply Nat.eq_of_mul_eq_mul_left pa
  calc
    _ = a'*(a*(v*D)) := by ac_rfl
    _ = _ := by rw [R.cross,←Nat.mul_assoc a',←eq,Nat.mul_assoc]

theorem Apex.upper {a' b' : Nat} (pa : 0<a) (pa' : 0<a') (pb' : 0<b') (eq : a*b'=a'*b) :
    u^3 ≤ k^2*(a'*cancellation) ∧ v^3 ≤ b'*cancellation := by
  have y := R.transfer pa eq
  have d : u*E ∣ a'*cancellation := by
    apply Nat.dvd_trans (commonScale (u*E) (v*D) a' (by rw [y];exact Nat.dvd_mul_left _ _))
    exact Nat.mul_dvd_mul_left _ R.loss
  have g : v*D ∣ b'*cancellation := by
    apply Nat.dvd_trans (commonScale (v*D) (u*E) b' (by rw [←y];exact Nat.dvd_mul_left _ _))
    rw [Nat.gcd_comm];exact Nat.mul_dvd_mul_left _ R.loss
  have cp : 0<cancellation := by decide
  constructor
  · calc
      _ = u*u^2 := by rw [Nat.pow_succ,Nat.mul_comm]
      _ ≤ u*(k*v)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left R.limit 2)
      _ = k^2*(u*v^2) := by rw [Nat.mul_pow];ac_rfl
      _ ≤ k^2*(u*E) := by
        have h := R.depth
        rw [R.step];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos pa' cp) d)
  · rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ R.depth) (Nat.le_of_dvd (Nat.mul_pos pb' cp) g)
end More67
