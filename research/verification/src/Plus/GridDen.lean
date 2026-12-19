import Plus.GridBound
import Poly
open Poly
namespace Screen
set_option maxHeartbeats 1600000
variable {s : Nat} {ps : List Box} {x : Rat}

/-- Every side of a nine-tile lattice solution is a multiple of three. -/
theorem side (h : Dissection (s:Int) 9 ps) : 3∣s := by
  have f := h.count
  cases ps with
  | nil => simp at f
  | cons a rest =>
    have g := h.areas a (by simp)
    have k : 3∣(s:Int)*(s:Int) := by
      change cellsInColumns a (a.b-a.a).toNat * (9:Int) = 6*(s:Int)*(s:Int) at g
      rw [Int.mul_assoc] at g
      omega
    have d := Int.dvd_iff_emod_eq_zero.mp k
    rw [Int.mul_emod] at d
    rcases (show (s:Int)%3=0 ∨ (s:Int)%3=1 ∨ (s:Int)%3=2 by omega) with z|z|z
    · omega
    all_goals rw [z] at d;omega

def lattice (s : Nat) (x : Rat) := ∃ a : Int, x*s=a
def grid (x : Rat) := -1<x ∧ x<1 ∧ Nat.lcm 3 x.den ≤ 504
def raw (x : Rat) := ∃ q : Nat, 3∣q ∧ 0<q ∧ q≤504 ∧
    ∃ p : Int, -(q:Int)<p ∧ p<(q:Int) ∧ x*q=p

theorem den : lattice s x ↔ x.den ∣ s := by
  constructor
  · rintro ⟨a,e⟩
    have v : x.num*(s:Int) = x.den*a := by
      apply Rat.intCast_inj.mp
      rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_natCast,
        ←Contact.O.reduced,←e];grind
    have y := congrArg Int.natAbs v
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at y
    exact Nat.Coprime.dvd_of_dvd_mul_left (show x.den.Coprime x.num.natAbs from
      Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm,x.reduced])) ⟨_,y⟩
  rintro ⟨j,e⟩
  refine ⟨x.num*j,?_⟩
  rw [e,Rat.intCast_mul,Rat.intCast_natCast,Rat.natCast_mul,←Contact.O.reduced];grind

theorem onGrid (k : 3∣s) (p : 0<s) (b : s≤504) (l : -1<x) (t : x<1) (g : lattice s x) :
    grid x := ⟨l,t,Nat.le_trans (Nat.le_of_dvd p (Nat.lcm_dvd k (den.mp g))) b⟩

theorem gridExact : grid x ↔ raw x := by
  constructor
  · rintro ⟨a,b,c⟩
    let q := Nat.lcm 3 x.den
    have h : 0<q := Nat.lcm_pos (by decide) x.den_pos
    obtain ⟨p,e⟩ := den.mpr (show x.den∣q from Nat.dvd_lcm_right _ _)
    refine ⟨q,Nat.dvd_lcm_left _ _,h,c,p,?_,?_,e⟩
    · apply Rat.intCast_lt_intCast.mp
      rw [Rat.intCast_neg,Rat.intCast_natCast,←e]
      have := Rat.mul_lt_mul_of_pos_right a (Rat.natCast_pos.mpr h);grind
    · apply Rat.intCast_lt_intCast.mp
      rw [Rat.intCast_natCast,←e]
      have := Rat.mul_lt_mul_of_pos_right b (Rat.natCast_pos.mpr h);grind
  rintro ⟨q,r,h,c,p,a,b,e⟩
  apply onGrid r h c _ _ ⟨p,e⟩
  · have y := Rat.intCast_lt_intCast.mpr a
    rw [Rat.intCast_neg,Rat.intCast_natCast,←e] at y
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt (Rat.natCast_pos.mpr h));grind
  have y := Rat.intCast_lt_intCast.mpr b
  rw [Rat.intCast_natCast,←e] at y
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt (Rat.natCast_pos.mpr h));grind
#print axioms side
#print axioms gridExact
end Screen
