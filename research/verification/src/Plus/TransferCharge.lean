import Plus.PinnedResult
open Contact hiding side cost
open Rect Two20
namespace Transfer19
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n j : Nat} {x y z a b h w : Rat}
  {xs ys zs us vs : List Box} {e v : Box}


theorem regularOne : O p (1:Rat) := by simpa using O.natural p 1

theorem totalTiny {f : Box → Rat} (w : ∀ d∈xs,tiny p (f d)) :
    tiny p (total xs f) := by
  induction xs with
  | nil => exact tiny.zero _
  | cons d xs ih =>
    rw [List.forall_mem_cons] at w
    rw [cons];exact w.1.add (ih w.2)

theorem scaleOne : small p x 1 ↔ O p x := by simp [small,show (1:Rat)⁻¹=1 by have := Rat.mul_inv_cancel (1:Rat) (by decide);grind]

theorem divCount (hp : Large p) (u : Square p xs) (a : Rat) : p∣count p a 1 xs := by
  have reg (z : Rat) : O p (window p a 1 a z) :=
    scaleOne.mp (delta (inside.center _ _ _) z)
  let F := window p a 1 a
  have g : tiny p (total xs (cost F)) := by
    rw [u.flux];exact tiny.of ((reg 1).sub (reg 0))
  have v : tiny p (total xs (fun d => unit p a 1 d-cost F d)) := by
    apply totalTiny;intro d n
    by_cases c : crosses p a 1 d
    · have i := hp.smallInv (fun w => crossing c (scaleOne.mpr w))
      unfold unit cost;rw [if_neg c.2]
      exact ((tiny.zero _).sub (i.scale ((reg d.r).sub (reg d.l))))
    rw [show cost F d=unit p a 1 d from noJump (u.correct d n) c]
    exact (tiny.zero _).change (by grind)
  rw [minus,counted] at v
  exact tiny.divides ((v.add g).change (by grind))

theorem uniform (hp : Large p) (u : Square p xs) (i : e∈xs) (h : O p e.w) :
    ∀ v∈xs,O p v.w := by
  have z := atLeastOne (q:=p) i (scaleOne.mpr h)
  have h₁ := divCount hp u e.l
  have l := Nat.le_of_dvd (by omega) h₁
  have w : kept p e.l 1 xs=xs := by
    have a := u.size
    exact List.Sublist.eq_of_length_le (List.filter_sublist) (by unfold count at l;omega)
  intro v n
  have f := keep.mp (w.symm ▸ n : v∈kept p e.l 1 xs)
  exact scaleOne.mp (f.2.2.diff f.2.1)

end Transfer19
