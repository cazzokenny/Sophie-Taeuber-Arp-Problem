import Poly.Lengths
namespace Poly.Lengths
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
/-- Multiply q by the factors of u_(j+2t)/u_j. -/
def up (q : Fr) (j : Nat) : Nat → Fr
  | 0 => q
  | t+1 => mul (up q j t) (j+2*t+1,j+2*t)
def away (x : Fr) : Prop :=
  260*x.1 > 261*x.2 ∨ 260*x.1 < 259*x.2
instance (x) : Decidable (away x) := by unfold away; infer_instance
def bounds (x : Fr) : Prop := positive x = true ∧ 8*x.1 ≤ 7*x.2
instance (x) : Decidable (bounds x) := by unfold bounds; infer_instance
def separation (x y : Fr) : Prop :=
  lt x y = true → 385*x.1*y.2 ≤ 384*y.1*x.2
instance (x y) : Decidable (separation x y) := by unfold separation; infer_instance
theorem extremal : (∀ q ∈ widths ++ heights, bounds q) ∧
    (∀ x ∈ widths, ∀ y ∈ widths, separation x y) := by decide +kernel
theorem lastComparisons :
    (∀ q ∈ widths, ∀ t ∈ List.range 12, away (up q (24-2*t) t)) ∧
    (∀ q ∈ heights, ∀ t ∈ List.range 12, away (up q (25-2*t) t)) := by
  decide +kernel
theorem tail (m : Nat) (hm : 260 ≤ m) {x : Fr} (h : away x) :
    m*x.1 > (m+1)*x.2 ∨ m*x.1 < (m-1)*x.2 := by
  rcases h with h | h
  · left
    have e : 260 * (m*x.1) > 260*((m+1)*x.2) := by
      have a := Nat.mul_lt_mul_of_pos_left h (show 0 < m by omega)
      have b := Nat.mul_le_mul_right x.2 hm
      grind
    exact Nat.lt_of_mul_lt_mul_left e
  · right
    have e : 260*(m*x.1) < 260*((m-1)*x.2) := by
      have a := Nat.mul_lt_mul_of_pos_left h (show 0 < m by omega)
      have b := Nat.mul_le_mul_right x.2 hm
      have c : (m-1)*x.2 + x.2 = m*x.2 := by rw [← Nat.succ_mul, show (m-1).succ = m by omega]
      grind
    exact Nat.lt_of_mul_lt_mul_left e
#print axioms extremal
#print axioms lastComparisons
#print axioms tail
end Poly.Lengths
