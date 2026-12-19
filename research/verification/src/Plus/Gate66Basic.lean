import Plus.Ring65Finite

/-! Weight inequalities obtained by multiplying pairs of linear cell bounds. -/
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

variable {k : Nat} {s a b c d : Int} {q : Charges} {w : Five}
set_option maxHeartbeats 2000000

def charge (l : Five) (e : Charges) : Int :=
  l.center*e.center + l.bottom*e.bottom + l.right*e.right + l.top*e.top + l.left*e.left

def dot (l w : Five) : Nat :=
  l.center*w.center + l.bottom*w.bottom + l.right*w.right + l.top*w.top + l.left*w.left

theorem pay (h : q.assign s k w) (l : Five) :
    (k:Int)*charge l q=(6*s^2)*(dot l w:Int) := by
  obtain ⟨⟨_,_,e⟩,⟨_,_,f⟩,⟨_,_,g⟩,⟨_,_,i⟩,⟨_,_,j⟩⟩ := h
  simp only [charge,dot,Int.natCast_add,Int.natCast_mul]
  grind => ring

theorem feePos (h : q.assign s k w) : 0 < (k:Int) := by
  have f := h.1.1
  have g := h.1.2.1
  omega

theorem passLt (h : q.assign s k w) (l r : Five)
    (j : 0 < charge r q - charge l q) : Nat.blt (dot l w) (dot r w) = true := by
  have x := Int.mul_lt_mul_of_pos_left (Int.sub_pos.mp j) (feePos h)
  rw [pay h l,pay h r] at x
  rw [Nat.blt_eq,← Int.ofNat_lt]
  exact Int.lt_of_mul_lt_mul_left x (Int.mul_nonneg (by decide) (by rw [Int.pow_succ,Int.pow_one];by_cases m : 0≤s;exact Int.mul_nonneg m m;exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)))

theorem passLe (h : q.assign s k w) (u : 0<s) (l r : Five)
    (j : 0 ≤ charge r q - charge l q) : Nat.ble (dot l w) (dot r w) = true := by
  have x := Int.mul_le_mul_of_nonneg_left (Int.sub_nonneg.mp j) (Int.le_of_lt (feePos h))
  rw [pay h l,pay h r] at x
  rw [Nat.ble_eq,← Int.ofNat_le]
  exact Int.le_of_mul_le_mul_left x (Int.mul_pos (by decide) (by rw [Int.pow_succ,Int.pow_one];exact Int.mul_pos u u))

theorem strictOf {x y g : Int} (e : g*x=y) (c : 0<g) (p : 0<y) : 0<x := by
  rw [← e] at p
  exact Int.lt_of_mul_lt_mul_left (by rw [Int.mul_zero];exact p) (Int.le_of_lt c)

theorem weakOf {x y g : Int} (e : g*x=y) (c : 0<g) (p : 0≤y) : 0≤x := by
  rw [← e] at p
  exact Int.le_of_mul_le_mul_left (by rw [Int.mul_zero];exact p) c

def gets (k : Nat) (i : Shape) (z : Flags) (w : Five) :=
  ∃ s a b c d, inCell i z s a b c d ∧ (evaluateFive i z s a b c d).assign s k w

end Gate66
