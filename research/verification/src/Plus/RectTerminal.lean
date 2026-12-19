import Plus.RectUnit
open Contact Poly Peel
namespace Rect
set_option maxHeartbeats 800000
variable {p n m i : Nat} {x y z w : Rat} {e : Box} {ts : List Box}
/-- nth entry equals R_(n+1), the relative span on the axis shortened
at odd weights. -/
def terminal : Nat → Rat
  | 0 => 1
  | j+1 => if (j+1)%2=0 then (↑(j+1:Nat)*(↑(j+2:Nat):Rat)⁻¹)*terminal j else terminal j
theorem natnz (l : 0<n) : (n:Rat)≠0 := by have := Rat.natCast_pos.mpr l;grind
theorem terminalPos (n : Nat) : 0<terminal n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [terminal];split
    · exact Rat.mul_pos (Rat.mul_pos (Rat.natCast_pos.mpr (by omega))
        (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))) ih
    exact ih
theorem terminalAtTwo (n : Nat) : small 2 (terminal n) (fact n:Rat) := by
  induction n with
  | zero => exact small.refl 2 (by decide : (1:Rat)≠0)
  | succ n ih =>
    rw [terminal,fact,Rat.natCast_mul]
    have a : (↑(n+1:Nat):Rat)≠0 := natnz (by omega)
    have odd (k : Nat) (h : k%2≠0) : O 2 (k:Rat)⁻¹ :=
      invNat (Junction.cop twoPrime (by omega)) (by omega)
    split
    · rename_i h
      refine small.times ?_ ih a (factnz _)
      apply (odd (n+2) (by omega)).change
      calc
        _ = (↑(n+2:Nat):Rat)⁻¹*(↑(n+1:Nat)*(↑(n+1:Nat):Rat)⁻¹) := by rw [Rat.mul_inv_cancel _ a];grind
        _ = _ := by grind
    · rename_i h
      exact (show small 2 1 ↑(n+1:Nat) from (odd _ h).change (by grind)).times ih a (factnz _) |>
        fun z => by rw [Rat.one_mul] at z;exact z

theorem terminalUnit (pr : IsPrime p) (a : n+1<p) :
    O p (terminal n) ∧ O p (terminal n)⁻¹ := by
  induction n with
  | zero => exact ⟨one _,(one p).change (by decide +kernel)⟩
  | succ n ih =>
    have t := ih (by omega)
    rw [terminal];split
    · have aa : (↑(n+1:Nat):Rat)≠0 := natnz (by omega)
      have bb := Rat.natCast_pos.mpr (show 0<n+2 by omega)
      have ee := Rat.mul_pos (Rat.natCast_pos.mpr (show 0<n+1 by omega)) (Rat.inv_pos.mpr bb)
      have r := terminalPos n
      refine ⟨((O.natural _ _).mul (less pr (by omega) (by omega))).mul t.1,?_⟩
      rw [invert (by grind) (by grind),invert aa (by have := Rat.inv_pos.mpr bb;grind),Rat.inv_inv]
      exact ((less pr (by omega) (by omega)).mul (O.natural p _)).mul t.2
    · exact t

theorem upperMoved (h : m≤n) (a : 1≤m) {y : Rat} (d : (m:Rat)*y=n*terminal (n-1)) :
    small 2 y (fact (m-1):Rat) := by
  have w := terminalAtTwo (n-1)
  have x := w.times (small.refl 2 (natnz (show 0<n by omega))) (factnz _) (natnz (by omega))
  have l (t : Nat) (b : 1≤t) : (fact (t-1):Rat)*t=fact t := by
    cases t with
    | zero => omega
    | succ t => rw [Nat.add_sub_cancel,fact,Rat.natCast_mul,Rat.mul_comm]
  rw [l n (by omega),Rat.mul_comm,←d] at x
  have u := x.trans (smallerFact 2 h) (factnz n)
  unfold small at u
  rw [← l m a,invert (factnz _) (natnz a)] at u
  apply u.change
  calc
    _ = y*(fact (m-1):Rat)⁻¹*((m:Rat)*(m:Rat)⁻¹) := by grind
    _ = _ := by rw [Rat.mul_inv_cancel _ (natnz a)];grind
#print axioms terminalAtTwo
end Rect
