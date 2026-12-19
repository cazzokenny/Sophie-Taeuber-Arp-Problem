import Plus.More67Full
namespace More67
open Narrow Poly
set_option maxHeartbeats 1500000
variable {a b k i j u v D E : Nat}
variable (R : Full a b k i j u v D E)
include R

theorem Full.second : E+24*u^2=(i+j)*prime*v^2 := by
  rw [R.step,show D+i*prime*v^2+24*u^2=(D+24*u^2)+i*prime*v^2 by omega,R.first]
  rw [Nat.add_mul,Nat.add_mul,Nat.add_comm]

theorem Full.transfer {a' b' : Nat} (pa : 0<a) (eq : a*b'=a'*b) :
    Full a' b' k i j u v D E := by
  refine ⟨R.index,R.up,R.vp,R.limit,R.cop,R.first,R.step,?_⟩
  apply Nat.eq_of_mul_eq_mul_left pa
  calc
    _ = a'*(a*(v*D)) := by ac_rfl
    _ = _ := by rw [R.cross,←Nat.mul_assoc a',←eq,Nat.mul_assoc]

theorem Full.unit (ca : ¬prime∣a) (cap : k≤1700000) : ¬prime∣u := by
  intro du
  have cv : ¬prime∣v := by
    intro dv
    have k := Nat.dvd_gcd du dv
    rw [R.cop.gcd_eq_one] at k
    exact (Nat.ne_of_gt prime_ok.1) (Nat.eq_one_of_dvd_one k)
  have ue : prime∣E := (Nat.dvd_add_iff_left (Nat.dvd_mul_left_of_dvd
    (show prime∣u^2 by rw [Nat.pow_two];exact Nat.dvd_mul_right_of_dvd du _) 24)).mpr
    (by rw [R.second];exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _)
  have d : prime^2 ∣ D := by
    apply ((Junction.cop prime_ok cv).pow_left 2).dvd_of_dvd_mul_left
    apply ((Junction.cop prime_ok ca).pow_left 2).dvd_of_dvd_mul_left
    rw [R.cross,Nat.pow_two]
    exact Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul du ue) _
  have e : prime^2∣j*prime*v^2 := by
    rw [←R.first];exact Nat.dvd_add d (Nat.dvd_mul_left_of_dvd
      ((Nat.pow_dvd_pow_iff (by decide : 2≠0)).mpr du) _)
  rw [Nat.pow_two prime,Nat.mul_comm j prime,Nat.mul_assoc] at e
  have l := R.index
  have w := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<prime) e
  exact smaller (by omega : 0<j) (by unfold prime;omega)
    (((Junction.cop prime_ok cv).pow_right 2).dvd_of_dvd_mul_right w)

theorem Full.ud (unit : ¬prime∣u) : Nat.gcd u D∣j := by
  have h := Nat.gcd_dvd_left u D
  have m : Nat.gcd u D ∣ j*prime*v^2 := by
    rw [←R.first,Nat.pow_two]
    exact Nat.dvd_add (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd h _) _)
  rw [Nat.mul_assoc] at m
  have g := Nat.dvd_gcd (Nat.dvd_mul_left_of_dvd h j) m
  rw [Nat.gcd_mul_left,((Junction.cop prime_ok unit).symm.mul_right
    (R.cop.pow_right 2)).gcd_eq_one,Nat.mul_one] at g
  exact g

theorem Full.ev : Nat.gcd E v∣24 := by
  have h := Nat.gcd_dvd_right E v
  have m : Nat.gcd E v ∣ 24*u^2 := (Nat.dvd_add_iff_right (Nat.gcd_dvd_left E v)).mpr
    (by rw [R.second,Nat.pow_two];exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd h _) _)
  have g := Nat.dvd_gcd (Nat.dvd_mul_left_of_dvd h 24) m
  rw [Nat.gcd_mul_left,(R.cop.symm.pow_right 2).gcd_eq_one,Nat.mul_one] at g
  exact g

theorem Full.ed (unit : ¬prime∣u) : Nat.gcd E D ∣ 24*i := by
  have m : Nat.gcd E D ∣ i*prime*v^2 :=
    (Nat.dvd_add_iff_right (Nat.gcd_dvd_right E D)).mpr (by rw [←R.step];exact Nat.gcd_dvd_left _ _)
  have n : Nat.gcd E D ∣ i*(24*u^2) := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right E D) i)).mpr
    rw [←Nat.mul_add,R.first,show i*(j*prime*v^2)=j*(i*prime*v^2) by ac_rfl]
    exact Nat.dvd_mul_left_of_dvd m _
  rw [←Nat.mul_assoc,Nat.mul_comm i 24] at n
  have g := Nat.dvd_gcd n (Nat.dvd_mul_left_of_dvd m 24)
  rw [show 24*(i*prime*v^2)=(24*i)*(prime*v^2) by ac_rfl,Nat.gcd_mul_left,
    (((Junction.cop prime_ok unit).symm.mul_right (R.cop.pow_right 2)).pow_left 2).gcd_eq_one,
    Nat.mul_one] at g
  exact g

theorem Full.loss (unit : ¬prime∣u) : Nat.gcd (u*E) (v*D) ∣ 1*j*(24*(24*i)) := by
  exact Nat.dvd_trans (commonMul _ _ _) (Nat.mul_dvd_mul
    (Nat.dvd_trans (commonRight _ _ _) (Nat.mul_dvd_mul
      (show Nat.gcd u v ∣ 1 by rw [R.cop.gcd_eq_one];exact Nat.dvd_refl _) (R.ud unit)))
    (Nat.dvd_trans (commonRight _ _ _) (Nat.mul_dvd_mul R.ev (R.ed unit))))
end More67
