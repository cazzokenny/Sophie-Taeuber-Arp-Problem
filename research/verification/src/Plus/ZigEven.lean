import Plus.ZigRun
open Poly
namespace Zig
set_option maxHeartbeats 1000000
theorem parity (a : Int) : (2∣a ∧ a^2%4=0) ∨ (¬2∣a ∧ a^2%4=1) := by
  rw [show a^2=a*a by grind,Int.mul_emod]
  rcases (show a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 by omega) with h|h|h|h <;> rw [h] <;> omega

theorem firstEven {A : Nat → Int} (g : rule 4 A) (z : 2∣A 0) : 2∣A 1 := by
  by_cases w : 2∣A 1
  · exact w
  let t := A 0^2+A 2^2-2*A 1^2
  have m : 4∣A 1*t := g 0
  have eq : 4∣t := by
    have u : IsPrime 2 := by constructor;decide;intro a l r;omega
    have d : (↑(2:Nat):Int) ∣ t := remove u w (Int.dvd_trans (by decide : (↑(2:Nat):Int)∣4) m)
    obtain ⟨n,e⟩ := d
    change t=2*n at e
    rw [e] at m
    have f : (2:Int) ∣ A 1*n := Int.dvd_of_mul_dvd_mul_left (by decide : (2:Int)≠0)
      (by rw [show (2:Int)*2=4 by decide];exact viaD m (by grind))
    obtain ⟨k,k1⟩ := remove u w f
    exact ⟨k,by change n=2*k at k1;omega⟩
  have := parity (A 0);have := parity (A 1);have := parity (A 2)
  unfold t at eq;omega

variable {s : Nat} {A : Nat → Int}
def primitive (s : Nat) (A : Nat → Int) := ∀ q : Nat, 1<q → q∣s → (∀ i, (q:Int)∣A i) → False
theorem moveRule (g : rule s A) {q : Nat} (d : q∣s) (i : Nat) :
    rule q (fun n => A (i+n)) := by
  intro j
  simp only [←Nat.add_assoc]
  exact Int.dvd_trans (Int.ofNat_dvd.mpr d) (g _)

theorem noFour (r : primitive s A) (g : rule s A) (d : 4∣s) (k : 2∣A 0) : False := by
  apply r 2 (by decide) (Nat.dvd_trans (by decide : 2∣4) d)
  intro i
  induction i with
  | zero => exact k
  | succ n ih => exact firstEven (moveRule g d n) (by simpa using ih)

theorem common (r : primitive s A) (g : rule s A) (q : Nat) (d : q∣s)
    (h : (q:Int)∣A 0) : q≤2 := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases l : q≤2
    · exact l
    have p : IsPrime q := by
      refine ⟨by omega,?_⟩
      intro a u v w
      obtain ⟨b,e⟩ := Nat.dvd_iff_mod_eq_zero.mpr w
      have f : a∣q := ⟨b,e⟩
      have j : b∣q := ⟨a,by rw [e,Nat.mul_comm]⟩
      have i : 1<b := by
        by_cases k : b=0
        · rw [k,Nat.mul_zero] at e;omega
        by_cases k : b=1
        · rw [k,Nat.mul_one] at e;omega
        omega
      have m := Nat.mul_lt_mul_of_pos_right u (show 0<b by omega)
      rw [Nat.one_mul] at m
      have small {x : Nat} (y : x<q) (z : x∣q) :=
        ih x y (Nat.dvd_trans z d) (Int.dvd_trans (Int.ofNat_dvd.mpr z) h)
      have aa : a=2 := by have := small v f;omega
      have bb : b=2 := by have := small (show b<q by omega) j;omega
      rw [aa,bb] at e
      apply noFour r g (by rw [e] at d;exact d)
      exact Int.dvd_trans (by rw [e];decide) h
    exfalso
    apply r q (by omega) d
    intro i
    induction i with
    | zero => exact h
    | succ n k => exact first p (by omega) (moveRule g d n) (by simpa using k)

theorem gcd (r : primitive s A) (g : rule s A) :
    let d := s.gcd ((s:Int)-A 0).natAbs
    d≤2 ∧ (d=2 → ¬4∣s) := by
  let d := s.gcd ((s:Int)-A 0).natAbs
  have u : d∣s := Nat.gcd_dvd_left _ _
  have v : (d:Int)∣ (s:Int)-A 0 := Int.natAbs_dvd_natAbs.mp (Nat.gcd_dvd_right _ _)
  have h : (d:Int)∣A 0 := viaD (Int.dvd_sub (Int.ofNat_dvd.mpr u) v) (by grind)
  exact ⟨common r g d u h,fun e k => noFour r g k (by change d=2 at e;rw [e] at h;exact h)⟩
end Zig
