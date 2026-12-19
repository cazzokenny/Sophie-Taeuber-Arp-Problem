import Plus.RectNotch
open Contact Poly Peel
namespace Rect
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
def level (x : Rat) (n : Nat) := small 2 x (↑(2^n:Nat))
def exactLevel (x : Rat) (n : Nat) := level x n ∧ ¬level x (n+1)

theorem twoPrime : IsPrime 2 := ⟨by decide,by intros;omega⟩
theorem tooSmall : ¬ (2^134:Nat) ∣ product false 3 135 := by decide +kernel

theorem payPower {q n x : Nat} (p : IsPrime q) (h : small q x (↑(q^n:Nat))) : q^n∣x := by
  have u := Nat.pow_pos (n:=n) (show 0<q by have := p.1;omega)
  apply O.divides (k:=q^n) h _ (Nat.dvd_refl _)
  have l := Rat.natCast_pos.mpr (show 0<q^n by omega)
  calc
    _ = (x:Rat)*(↑(q^n:Nat)*(↑(q^n:Nat):Rat)⁻¹) := by grind
    _ = _ := by rw [Rat.mul_inv_cancel _ (by grind)];grind

theorem monotone (l a b : Nat) (h : a≤b) :
    product false l a ∣ product false l b := by
  induction a generalizing l b with
  | zero => simp [product]
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b => rw [product,product];exact Nat.mul_dvd_mul_left _ (ih _ _ (by omega))

theorem bound139 {M : Nat} {u v : Rat} {ts : List Box} (h : Notch M 3 u v ts)
    (hu : level u 134) : 139≤M := by
  have a := h.upper twoPrime
  have g := small.trans a hu (by have := h.first;grind)
  have k := payPower twoPrime g
  have := h.size
  by_cases z : M<139
  · exact False.elim (tooSmall (Nat.dvd_trans k (monotone _ _ _ (by omega))))
  · omega
#print axioms bound139
end Rect
