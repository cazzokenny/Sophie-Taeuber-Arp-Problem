import Plus.StepLawBound
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1200000
variable {q n : Nat} {a b : Int}

inductive Monic : Nat → (Int → Int) → Prop where
  | one : Monic 0 (fun _ => 1)
  | next {n f} (m : Monic n f) (c : Int) : Monic (n+1) (fun x => x*f x+c)

theorem Monic.diff {f : Int → Int} (m : Monic (n+1) f) (a : Int) :
    ∃ g, Monic n g ∧ ∀ x, f x-f a=(x-a)*g x := by
  induction n generalizing f with
  | zero =>
    cases m with
    | next p c =>
      cases p
      exact ⟨_,.one,fun x => by grind⟩
  | succ n ih =>
    cases m with
    | @next _ u p c =>
      obtain ⟨g,k,h⟩ := ih p
      exact ⟨_,k.next (u a),fun x => by
        have e : x*u x-x*u a=x*((x-a)*g x) := by rw [←h x];grind
        grind⟩

theorem rootBound {f : Int → Int} (p : IsPrime q) (m : Monic n f)
    (xs : List Int) (w : xs.Pairwise (fun x y => ¬(q:Int)∣x-y))
    (h : ∀ x∈xs,(q:Int)∣f x) : xs.length≤n := by
  induction n generalizing xs f with
  | zero =>
    cases m
    cases xs with
    | nil => simp
    | cons a t =>
      have := Int.le_of_dvd (by decide : (0:Int)<1) (h a List.mem_cons_self)
      have := p.1;omega
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons a t =>
      obtain ⟨g,z,k⟩ := m.diff a
      have r := List.pairwise_cons.mp w
      apply Nat.succ_le_succ
      apply ih z t r.2
      intro x hx
      have v := Int.dvd_sub (h _ (List.mem_cons_of_mem a hx)) (h a List.mem_cons_self)
      rw [k] at v
      have d : ¬(q:Int)∣x-a := fun u => r.1 _ hx (Zig.viaD (Int.dvd_neg.mpr u) (by grind))
      exact Zig.remove p d v

theorem powers (n : Nat) : Monic n (fun x => x^n) := by
  induction n with
  | zero => simpa only [Int.pow_zero] using Monic.one
  | succ n ih =>
    have t : (fun x : Int => x^(n+1))=(fun x : Int => x*x^n+0) := by
      funext x;rw [Int.pow_succ];grind
    rw [t];exact ih.next _

theorem minusOne (h : 0<n) : Monic n (fun x => x^n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    have t : (fun x : Int => x^(n+1)-1)=(fun x : Int => x*x^n+ -1) := by
      funext x;rw [Int.pow_succ];grind
    rw [t];exact (powers n).next _
end Local05
