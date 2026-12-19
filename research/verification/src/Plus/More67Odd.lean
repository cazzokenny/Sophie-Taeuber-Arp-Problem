import Plus.More67Even
import Plus.More67Prime
namespace More67
open Poly Narrow Count15
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
variable {a b q i j u v s t x y : Nat}

theorem dropMod (e : q∣y) (x : Nat) : (x+y)%q=x%q := by
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd e,Nat.add_zero,Nat.mod_mod]

theorem smaller (h : 0<x) (l : x<q) : ¬q∣x := fun d =>
  (Nat.not_le.mpr l) (Nat.le_of_dvd h d)

def blocker (q : Nat) : Bool :=
  bigPrime q && (q%2==1) && products.all fun x =>
    nonSq q ((q-1)*x) && nonSq q x && nonSq q (2*x) && nonSq q (4*x)

theorem oddBase (pb : 0<b) (unit : ¬prime∣a) (qa : q∣a) (qb : ¬q∣b)
    (ok : blocker q=true) (il : 1≤i) (ih : i≤2) (jl : 1≤j) (jh : j≤2) :
    ¬Root (Beq (24*(a:Int)^2) (prime*(b:Int)^2) i j) := by
  intro root
  obtain ⟨u,v,s,t,Q⟩ := boxBase (by
    by_cases z : a=0
    · rw [z] at unit;exact False.elim (unit (Nat.dvd_zero _))
    omega) pb il ih jl jh root
  obtain ⟨c,d,e,f,R⟩ := Q.parts pb unit
  simp only [blocker,Bool.and_eq_true,beq_iff_eq] at ok
  have p := bigPrime_ok ok.1.1
  have h := ok.1.1
  simp only [bigPrime,Bool.and_eq_true,Nat.blt_eq] at h
  have hi : q<2000000 := by omega
  have nq : ¬q∣6 := smaller (by decide) (by omega)
  have kp : ¬q∣prime := fun z => prime_ok.2 q p.1 (by unfold prime;omega) (Nat.mod_eq_zero_of_dvd z)
  have st : q∣s*t := by
    apply ((Junction.cop p kp).mul_right ((Junction.cop p qb).pow_right 2)).dvd_of_dvd_mul_left
    rw [←Nat.mul_assoc,←Q.eq,Nat.pow_two]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd
      (Nat.dvd_mul_right_of_dvd qa _) _) _) _
  have nu : ¬q∣u := fun z => (Q.disjoint p nq).2.1 (Nat.dvd_mul_right_of_dvd z _) st
  obtain ⟨m,hm⟩ := R.U
  obtain ⟨n,hn⟩ := R.V
  have eq : c*d*(m*n)^2=u*v := by rw [hm,hn];grind
  have r := List.all_eq_true.mp ok.2 _ R.check.1
  simp only [Bool.and_eq_true] at r
  rcases splitPrime p st with z|z
  · apply noSq (w:=m*n) p ok.1.2 hi r.1.1.1 nu
    rw [Nat.mul_assoc,eq,←dropMod (Nat.dvd_mul_left_of_dvd z u)]
    have k : (q-1)*(u*v)+u*s = u^2+q*(u*v) := by
      rw [Q.sum,show q*(u*v)=(q-1+1)*(u*v) by rw [Nat.sub_add_cancel (by omega)]];grind
    rw [k,dropMod (Nat.dvd_mul_right _ _)]
  · have test : nonSq q (i*j*(c*d))=true := by
      rcases (show i*j=1 ∨ i*j=2 ∨ i*j=4 by
        rcases (show i=1 ∨ i=2 by omega) with h|h <;> rw [h] <;> omega) with e|e|e
      · rw [e,Nat.one_mul];exact r.1.1.2
      · rw [e];exact r.1.2
      · rw [e];exact r.2
    have nj : ¬q∣j*u := fun w => nu ((Junction.cop p
      (smaller (by omega : 0<j) (by omega))).dvd_of_dvd_mul_left w)
    apply noSq (w:=m*n) p ok.1.2 hi test nj
    rw [Nat.mul_assoc (i*j),eq,show i*j*(u*v)=(j*u)^2+j*u*t by
      rw [show i*j*(u*v)=j*u*(i*v) by ac_rfl,←Q.gap];grind,
      dropMod (Nat.dvd_mul_left_of_dvd z _)]
end More67
