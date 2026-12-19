import Plus.StepSelLocal
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000

namespace Arch
abbrev Stream := Nat → Rat

def Near (x y r : Rat) := -r<x-y ∧ x-y<r
def Towards (f g : Stream) :=
  ∀ r : Rat,0<r → ∃ N,∀ m n : Nat,N≤m → N≤n → Near (f m) (g n) r

variable {f g h u : Stream} {r s x y z : Rat}

theorem Near.rev (a : Near x y r) : Near y x r := by unfold Near at *;grind
theorem Near.cut (a : Near x y r) (b : Near y z s) : Near x z (r+s) := by unfold Near at *;grind

theorem Towards.rev (a : Towards f g) : Towards g f := by
  intro r l
  obtain ⟨N,k⟩ := a r l
  exact ⟨N,fun _ _ i j => (k _ _ j i).rev⟩

theorem Towards.chain (a : Towards f g) (b : Towards g h) : Towards f h := by
  intro r l
  obtain ⟨N,k⟩ := a (r/2) (by grind)
  obtain ⟨M,w⟩ := b (r/2) (by grind)
  refine ⟨N+M,fun m n i j => ?_⟩
  have e := (k m (N+M) (by omega) (by omega)).cut (w (N+M) n (by omega) (by omega))
  rwa [show r/2+r/2=r by grind] at e

theorem Towards.neg (a : Towards f g) : Towards (fun n => -f n) (fun n => -g n) := by
  intro r l
  obtain ⟨N,k⟩ := a r l
  refine ⟨N,fun m n i j => ?_⟩
  have e := k _ _ i j
  unfold Near at *;grind

theorem Towards.add (a : Towards f g) (b : Towards h u) :
    Towards (fun n => f n+h n) (fun n => g n+u n) := by
  intro r l
  obtain ⟨N,k⟩ := a (r/2) (by grind)
  obtain ⟨M,w⟩ := b (r/2) (by grind)
  refine ⟨N+M,fun m n i j => ?_⟩
  have e := k m n (by omega) (by omega)
  have t := w m n (by omega) (by omega)
  unfold Near at *;grind

theorem Towards.bound (a : Towards f g) :
    ∃ (B : Rat) (N : Nat),0<B ∧ ∀ n,N≤n → Near (f n) 0 B := by
  obtain ⟨N,k⟩ := a 1 (by decide)
  refine ⟨max (g N) (-g N)+1,N,?_,?_⟩
  · rw [Rat.max_def];split <;> grind
  intro n h
  have v := k n N h (Nat.le_refl _)
  unfold Near at *
  rw [Rat.max_def];split <;> grind

theorem Near.prod (a : Near x 0 r) (b : Near y 0 s) (_l : 0<r) (k : 0<s) :
    Near (x*y) 0 (r*s) := by
  unfold Near at *
  by_cases e : 0≤x
  · have u := Rat.mul_le_mul_of_nonneg_left (show -s≤y by grind) e
    have v := Rat.mul_le_mul_of_nonneg_left (show y≤s by grind) e
    have := Rat.mul_lt_mul_of_pos_right (show x<r by grind) k
    grind
  have u := Rat.mul_le_mul_of_nonneg_left (show -s≤y by grind) (show 0≤ -x by grind)
  have v := Rat.mul_le_mul_of_nonneg_left (show y≤s by grind) (show 0≤ -x by grind)
  have := Rat.mul_lt_mul_of_pos_right (show -x<r by grind) k
  grind
end Arch
end Sel05
