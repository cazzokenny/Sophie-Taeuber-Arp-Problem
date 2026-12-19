import Plus.StepCuts
open Poly Peel
namespace Guill05
set_option maxHeartbeats 1200000
variable {x y w r u s d : Rat}

theorem transpose : Trap.Rect w r x y ↔ Trap.Rect r w y x := by
  unfold Trap.Rect;grind

theorem column (l : 0≤s) (k : s≤w) :
    ((Trap.Rect w r x y ∧ x≤s) ↔ Trap.Rect s r x y) ∧
    ((Trap.Rect w r x y ∧ s≤x) ↔ Trap.Rect (w-s) r (x-s) y) := by
  unfold Trap.Rect;grind

/-- Both closed children, including the common chord. -/
theorem diagonal (l : w≤s) (k : s≤r) :
    ((Trap.Rect w r x y ∧ x+y≤s) ↔ Trap.Inside w s x y) ∧
    ((Trap.Rect w r x y ∧ s≤x+y) ↔ Trap.Inside w (w+r-s) (w-x) (r-y)) := by
  unfold Trap.Rect Trap.Inside;grind

theorem bottom (a : w≤r) (l : s≤w) :
    (Trap.Rect w r x y ∧ x+y≤s) ↔ Trap.Inside s s x y := by
  unfold Trap.Rect Trap.Inside;grind

theorem top (a : w≤r) (l : r≤s) :
    (Trap.Rect w r x y ∧ s≤x+y) ↔ Trap.Inside (w+r-s) (w+r-s) (w-x) (r-y) := by
  unfold Trap.Rect Trap.Inside;grind

theorem crossBases (l : 0≤s) (k : s≤u) :
    ((Trap.Inside u r x y ∧ x≤s) ↔ Trap.Inside s r x y) ∧
    ((Trap.Inside u r x y ∧ s≤x) ↔ Trap.Inside (u-s) (r-s) (x-s) y) := by
  unfold Trap.Inside;grind

theorem legBelow (l : 0≤d) (k : u+d≤r) :
    ((Trap.Inside u r x y ∧ y≤d) ↔ Trap.Rect u d x y) ∧
    ((Trap.Inside u r x y ∧ d≤y) ↔ Trap.Inside u (r-d) x (y-d)) := by
  unfold Trap.Rect Trap.Inside;grind

theorem legAbove (l : 0≤d) (k : r≤u+d) :
    (Trap.Inside u r x y ∧ d≤y) ↔ Trap.Inside (r-d) (r-d) x (y-d) := by
  unfold Trap.Inside;grind

theorem otherLeg :
    ((Trap.Inside u r x y ∧ x+y≤s) ↔ (Trap.Inside u r x (r-x-y) ∧ r-s≤r-x-y)) ∧
    ((Trap.Inside u r x y ∧ s≤x+y) ↔ (Trap.Inside u r x (r-x-y) ∧ r-x-y≤r-s)) := by
  unfold Trap.Inside;grind

theorem triangleBranches (l : 0<s) (k : s<r) :
    ((Trap.Inside r r x y ∧ x+y≤s) ↔ Trap.Inside s s x y) ∧
    ((Trap.Inside r r x y ∧ s≤y) ↔ Trap.Inside (r-s) (r-s) x (y-s)) ∧
    ((Trap.Inside r r x y ∧ s≤x) ↔ Trap.Inside (r-s) (r-s) (x-s) y) := by
  unfold Trap.Inside;grind

theorem sameBox : rect x y=rect w r ↔ (x=w ∧ y=r) ∨ (x=r ∧ y=w) := by
  simp only [rect,Shape.box.injEq,Rat.min_def,Rat.max_def]
  split <;> split <;> grind
end Guill05
