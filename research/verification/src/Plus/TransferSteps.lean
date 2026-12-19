import Plus.TransferWidths
open Contact hiding side cost
open Rect Two20
namespace Transfer19
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n j : Nat} {x y z a b h w : Rat}
  {xs ys zs us vs : List Box} {e v : Box}


def Phase (p j : Nat) (x y : Rat) :=
  (p<j ∧ Regular p x ∧ Regular p y) ∨
  (p=j ∧ tiny p x ∧ Regular p y) ∨
  (j<p ∧ ((tiny p x ∧ ¬O p y) ∨ (¬O p x ∧ tiny p y)))

theorem baseDistinct (hp : Large p) (u : Square n xs) (l : n≤p)
    (f : Phase p n x y) (b : 0<y) (i : e∈xs) (k : v∈xs) :
    x*e.w≠y*v.w := by
  rcases f with ⟨h,_⟩|⟨rfl,h,t⟩|⟨j,⟨h,t⟩|⟨h,t⟩⟩
  · omega
  · exact endpoint hp u h t b i k
  · exact before hp u j h t i k
  exact Ne.symm (before hp u j t h k i)

theorem nearby (hp : Large p) (h : 0<j) (t : j<2*p) (w : j≠p) : Regular p (j:Rat) := by
  have v : ¬p∣j := by
    rintro ⟨a,rfl⟩
    by_cases l : 2≤a
    · have := Nat.mul_le_mul_left p l;omega
    have : a=0 ∨ a=1 := by omega
    rcases this with rfl|rfl <;> simp_all
  exact ⟨O.natural _ _,invNat (Junction.cop hp.prime v) h⟩

theorem Regular.mul (i : Regular p x) (j : Regular p y) (a : 0<x) (b : 0<y) :
    Regular p (x*y) := by
  rw [Regular,Rect.invert (by grind) (by grind)]
  exact ⟨i.1.mul j.1,i.2.mul j.2⟩

theorem phaseNext (hp : Large p) (i : 0<j) (h : j<2*p)
    (a0 : 0<a) (x0 : 0<x) (z0 : 0<z) (u : Regular p a)
    (f : Phase p (j+1) x y) (r : z*x=(j:Rat)*a) : Phase p j z x := by
  have d : x*z=(j:Rat)*a := (Rat.mul_comm x z).trans r
  have g := Rat.mul_pos (Rat.natCast_pos.mpr i) a0
  have step (v : j≠p) := (nearby hp i h v).mul u (Rat.natCast_pos.mpr i) a0
  rcases f with ⟨t,b,_⟩|⟨t,b,_⟩|⟨t,⟨b,_⟩|⟨b,_⟩⟩
  · by_cases l : p=j
    · right;left
      subst j
      exact ⟨rfl,((tiny.of u.1).mul b.2).change (by
        rw [←r,Rat.mul_assoc,Rat.mul_inv_cancel _ (by grind)];grind),b⟩
    left
    have w := step (by omega)
    have e : O p ((x*z)⁻¹) := w.2.change (by rw [d])
    rw [invert (by grind) (by grind)] at e
    exact ⟨by omega,⟨cancelLocal (w.1.change d.symm) (by grind) b.2,
      (b.1.mul e).change (by rw [←Rat.mul_assoc,Rat.mul_inv_cancel _ (by grind)];grind)⟩,b⟩
  · exact .inr (.inr ⟨by omega,.inr ⟨Split20.keepTiny hp b d (step (by omega)).2 g,b⟩⟩)
  · exact .inr (.inr ⟨by omega,.inr ⟨Split20.keepTiny hp b d (step (by omega)).2 g,b⟩⟩)
  exact .inr (.inr ⟨by omega,.inl ⟨Split20.keepPole hp b d (step (by omega)).1,b⟩⟩)

end Transfer19
