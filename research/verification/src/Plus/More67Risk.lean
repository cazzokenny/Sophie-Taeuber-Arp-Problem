import Plus.More67Fall
import Plus.More67Count
namespace More67
open Narrow Poly
set_option maxHeartbeats 1700000
variable {N M c t x u v F o q : Nat}

structure Risk (N c t x u v F o : Nat) : Prop where
  range : t≤N
  index : 1≤c ∧ c≤3
  positive : 0<x
  adjacent : o+1=2*N ∨ o=2*N+1
  primitive : u.Coprime v
  form : F+24*u^2=c*prime*v^2
  divides : fall (2*N) t ∣ x*F*fall o t
  cube : x^3≤2^172 * 4^t * choose N t

theorem limited (ci : 1≤c ∧ c≤3) (cop : u.Coprime v)
    (form : F+24*u^2=c*prime*v^2) : ¬32∣F := by
  have table : ∀ c∈[1,2,3],∀i∈squareTable 32,∀j∈squareTable 32,
      (24*i)%32=(c*prime*j)%32 → i%2=0 ∧ j%2=0 := by decide +kernel
  intro d
  have h := congrArg (·%32) form
  dsimp at h
  rw [Nat.add_comm,dropMod d,Nat.mul_mod 24, Nat.mul_mod (c*prime)] at h
  have m : c∈[1,2,3] := by simp;omega
  have p : Valid 32 := by unfold Valid;decide +kernel
  have z := table c m _ (inTable p u) _ (inTable p v) (by
    rw [Nat.mul_mod 24,Nat.mul_mod (c*prime),Nat.mod_mod,Nat.mod_mod];exact h)
  have invert (n : Nat) (e : n^2%32%2=0) : 2∣n := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2∣32),Nat.pow_two] at e
    exact (splitPrime pTwo (Nat.dvd_of_mod_eq_zero e)).elim id id
  have k := Nat.dvd_gcd (invert u z.1) (invert v z.2)
  rw [cop.gcd_eq_one] at k
  contradiction

theorem avoidForm (ci : 1≤c ∧ c≤3) (cop : u.Coprime v)
    (form : F+24*u^2=c*prime*v^2) (h : good c q=true) : ¬q∣F := by
  simp only [good,Bool.and_eq_true,beq_iff_eq,Nat.blt_eq] at h
  have p := midPrime_ok h.1.1.1
  have low : 40<q := by
    have k := h.1.1.1
    unfold midPrime at k
    split at k <;> rename_i g
    · rw [Nat.blt_eq] at g;omega
    simp only [Bool.and_eq_true,Nat.blt_eq] at k;omega
  intro f
  have un : ¬q∣u := by
    intro a
    have d : q∣c*prime*v^2 := by
      rw [←form,Nat.pow_two]
      exact Nat.dvd_add f (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd a _) _)
    have kp : ¬q∣prime := fun z => prime_ok.2 q p.1 (by unfold prime;omega) (Nat.mod_eq_zero_of_dvd z)
    have v2 := ((Junction.cop p (smaller (by omega : 0<c) (by omega))).mul_right
      (Junction.cop p kp)).dvd_of_dvd_mul_left d
    rw [Nat.pow_two] at v2
    have g := Nat.dvd_gcd a ((splitPrime p v2).elim id id)
    rw [cop.gcd_eq_one] at g
    have := Nat.eq_one_of_dvd_one g;omega
  have r : ¬q∣24*u := fun a =>
    un ((Junction.cop p (smaller (by decide : 0<24) (by omega))).dvd_of_dvd_mul_left a)
  apply noSq (w:=v) p h.1.1.2 h.1.2 h.2 r
  have w : 24*c*prime*v^2=(24*u)^2+24*F := by
    rw [show 24*c*prime*v^2=24*(c*prime*v^2) by ac_rfl,←form];grind
  rw [w,dropMod (Nat.dvd_mul_left_of_dvd f _)]

variable (R : Risk N c t x u v F o)
include R

theorem Risk.two : 2^strength t ∣ 16*x := by
  have l := R.range
  have a := R.adjacent
  have d := Nat.dvd_trans (strongEven _ _) R.divides
  have cd := (Junction.cop pTwo (fallOdd (h:=o) (t:=t) (by omega) (by omega))).pow_left (strength t)
  exact consumption (i:=4) (limited R.index R.primitive R.form) (cd.dvd_of_dvd_mul_right d)

theorem Risk.force (small : M≤N) (big : N≤M+1)
    (hit : M%q+1<t) (wide : 2*t<q) (h : good c q=true) : q∣x := by
  have p := midPrime_ok (show midPrime q=true by
    simp only [good,Bool.and_eq_true] at h;exact h.1.1.1)
  let i := M%q+(N-M)
  have m : i<t := by unfold i;omega
  have f : q∣2*N-2*i := by
    have e := Nat.mod_add_div M q
    exact ⟨2*(M/q),by rw [←Nat.mul_assoc,Nat.mul_comm q 2,Nat.mul_assoc];unfold i;omega⟩
  have d := Nat.dvd_trans (fallMul f m) R.divides
  have no := More67.adjacent p (Nat.mul_le_mul_left 2 R.range) R.adjacent wide f m
  exact (Junction.cop p (avoidForm R.index R.primitive R.form h)).dvd_of_dvd_mul_right
    ((Junction.cop p no).dvd_of_dvd_mul_right d)
end More67
