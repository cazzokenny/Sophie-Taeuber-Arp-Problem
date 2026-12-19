import Plus.More67Cancel
import Plus.More67Coverage
namespace More67
open Narrow
set_option maxHeartbeats 1800000
variable {a b k i j u v D E r s x y : Nat}

theorem modCancel (co : Nat.Coprime r x) (h : a*x%r=b*x%r) : a%r=b%r := by
  have aux (a b : Nat) (e : a*x%r=b*x%r) (l : a≤b) : a%r=b%r := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Nat.add_mul] at e
    obtain ⟨m,n,t⟩ := Nat.mod_eq_mod_iff.mp e
    have eq : r∣z*x := by
      have g : m*r=z*x+n*r := by omega
      exact (Nat.dvd_add_iff_left (Nat.dvd_mul_left r n)).mpr (by rw [←g];exact Nat.dvd_mul_left _ _)
    rw [dropMod (co.dvd_of_dvd_mul_right eq)]
  rcases Nat.le_total a b with l|l
  · exact aux a b h l
  exact (aux b a h.symm l).symm

variable (R : Full a b k i j u v D E)
include R

theorem Full.denDiv : v∣24*b := by
  have d : v∣b*u*E := by
    rw [Nat.mul_assoc,←R.cross]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
  have h : v∣b*u*(24*u^2) := (Nat.dvd_add_iff_right d).mpr (by
    rw [←Nat.mul_add,R.second,Nat.pow_two];exact Nat.dvd_mul_left_of_dvd
      (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _) _)
  rw [show b*u*(24*u^2)=24*b*u^3 by rw [Nat.pow_succ u 2];ac_rfl] at h
  exact (R.cop.symm.pow_right 3).dvd_of_dvd_mul_right h

theorem Full.congruence (unit : ¬prime∣u) :
    576*a%(prime*v)=24*(24*b/v)*u%(prime*v) := by
  have co := ((Junction.cop prime_ok unit).mul_left (R.cop.symm.pow_left 2)).pow_right 2
  have e : 24*a*v%(prime*v^2)=24*b*u%(prime*v^2) := by
    apply modCancel co
    apply Nat.mod_eq_mod_iff.mpr
    refine ⟨b*u*(i+j),a*v*j,?_⟩
    calc
      _ = a*v*(24*u^2)+b*u*(E+24*u^2) := by
        rw [R.second];congr 1 <;> ac_rfl
      _ = b*u*(24*u^2)+a*v*(D+24*u^2) := by
        rw [Nat.mul_add (b*u),Nat.mul_add (a*v) D,Nat.mul_assoc b u E,←R.cross];grind
      _ = _ := by rw [R.first];congr 1 <;> ac_rfl
  obtain ⟨m,n,h⟩ := Nat.mod_eq_mod_iff.mp e
  apply Nat.mod_eq_mod_iff.mpr
  refine ⟨24*m,24*n,?_⟩
  apply Nat.eq_of_mul_eq_mul_right R.vp
  calc
    _ = 24*(24*a*v + m*(prime*v^2)) := by rw [Nat.pow_two];grind
    _ = 24*(24*b*u + n*(prime*v^2)) := by rw [h]
    _ = _ := by
      have d := Nat.div_mul_cancel R.denDiv
      rw [Nat.add_mul,Nat.mul_right_comm (24*(24*b/v)) u v,Nat.mul_assoc 24 (24*b/v),d,
        Nat.pow_two];grind

theorem Full.depth (cap : k≤1700000) :
    j*(prime-24*k^2)*v^2 ≤ D := by
  have l := R.index.2.1
  have s : 24*k^2≤prime := by
    have := Nat.pow_le_pow_left cap 2
    unfold prime;omega
  have e := Nat.mul_le_mul_left (24:Nat) (Nat.pow_le_pow_left (Nat.le_of_lt R.limit) 2)
  have h : 24*u^2≤j*(24*k^2)*v^2 := by
    apply Nat.le_trans e
    rw [Nat.mul_pow,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_right (24*k^2) l)
  apply Nat.le_of_add_le_add_right (b:=24*u^2)
  apply Nat.le_trans (Nat.add_le_add_left h _)
  rw [←Nat.add_mul,←Nat.mul_add,Nat.sub_add_cancel s,R.first]
  exact Nat.le_refl _

theorem Full.denBound (pb : 0<b) (unit : ¬prime∣u) (cap : k≤1700000) :
    v^3≤bound k b := by
  have d : v*D∣b*(1*j*(24*(24*i))) := by
    apply Nat.dvd_trans (commonScale (v*D) (u*E) b (by rw [←R.cross];exact Nat.dvd_mul_left _ _))
    rw [Nat.gcd_comm];exact Nat.mul_dvd_mul_left _ (R.loss unit)
  have h := R.index
  have p : 0<i := h.1
  have q : 0<j := h.2.1
  have hp : 0<prime-24*k^2 := by have := Nat.pow_le_pow_left cap 2;unfold prime;omega
  have z : 0<b*(1*j*(24*(24*i))) := Nat.mul_pos pb (Nat.mul_pos
    (Nat.mul_pos (by decide) q) (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) p)))
  apply (Nat.le_div_iff_mul_le hp).mpr
  apply Nat.le_of_mul_le_mul_left _ q
  calc
    j*(v^3*(prime-24*k^2)) = v*(j*(prime-24*k^2)*v^2) := by rw [Nat.pow_succ v 2];ac_rfl
    _ ≤ v*D := Nat.mul_le_mul_left _ (R.depth cap)
    _ ≤ b*(1*j*(24*(24*i))) := Nat.le_of_dvd z d
    _ = j*(576*i*b) := by grind
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))

theorem Full.necessary (pb : 0<b) (unit : ¬prime∣u) (cap : k≤1700000) :
    Necessary k a b :=
  ⟨v,R.vp,R.denDiv,R.denBound pb unit cap,fun g => g _ R.up R.limit (R.congruence unit)⟩
end More67
