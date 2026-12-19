import Plus.StepSelUniversal
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {R : Type} [CommRing R] {A B X Y : R}

def Smooth (A B : R) := UnitV A ∧ UnitV B ∧ UnitV (B-A)
def On (A B X Y : R) := Y*Y=X*(X+A)*(X+B)

structure Roots (A B X Y : R) where
  r : R
  s : R
  t : R
  first : r*r=X
  mid : s*s=X+A
  last : t*t=X+B
  prod : r*s*t=Y

/-- Affine tangent equations for a half of (X,Y), on the open where V is a unit. -/
structure Half (A B X Y : R) where
  U : R
  V : R
  m : R
  live : UnitV V
  curve : On A B U V
  tangent : 2*V*m=(U+A)*(U+B)+U*(U+B)+U*(U+A)
  horiz : m*m=X+A+B+2*U
  vert : m*(U-X)-V=Y

namespace Roots
variable (w : Roots A B X Y)

theorem ext {x y : Roots A B X Y} (l : x.r=y.r) (k : x.s=y.s) (t : x.t=y.t) : x=y := by
  cases x;cases y;congr

def u := (w.r+w.s)*(w.r+w.t)
def v := w.u*(w.s+w.t)
def slope := w.r+w.s+w.t

theorem coords : w.u+A=(w.r+w.s)*(w.s+w.t) ∧ w.u+B=(w.r+w.t)*(w.s+w.t) := by
  have := w.first;have := w.mid;have := w.last;unfold u;grind

theorem openPart (h : Smooth A B) : UnitV w.v := by
  obtain ⟨a,b,c⟩ := h
  have := w.first;have := w.mid;have := w.last
  rw [show A=w.s*w.s-w.r*w.r by grind] at a
  rw [show B=w.t*w.t-w.r*w.r by grind] at b
  rw [show B-A=w.t*w.t-w.s*w.s by grind] at c
  exact (a.diff.mul b.diff).mul c.diff

def half (h : Smooth A B) : Half A B X Y where
  U := w.u
  V := w.v
  m := w.slope
  live := w.openPart h
  curve := by
    unfold On
    rw [w.coords.1,w.coords.2]
    unfold v u;grind
  tangent := by
    rw [w.coords.1,w.coords.2]
    unfold v u slope;grind
  horiz := by
    have := w.first;have := w.mid;have := w.last
    unfold slope u;grind
  vert := by
    have := w.first;have := w.prod
    unfold slope v u;grind

theorem unique {w z : Roots A B X Y} (h : Smooth A B) (e : w.half h=z.half h) : w=z := by
  have ue : w.u=z.u := congrArg Half.U e
  have ve : w.v=z.v := congrArg Half.V e
  have m : w.slope=z.slope := congrArg Half.m e
  have c := (w.half h).curve
  change w.v*w.v=w.u*(w.u+A)*(w.u+B) at c
  have a := (w.openPart h).mul (w.openPart h)
  rw [c] at a
  have f (t : Roots A B X Y) :
      t.u*(t.slope-t.r)=t.v ∧ (t.u+A)*(t.slope-t.s)=t.v ∧ (t.u+B)*(t.slope-t.t)=t.v := by
    rw [t.coords.1,t.coords.2];unfold slope v u;grind
  have g := f w
  have k := f z
  apply ext
  · apply a.left.left.cancel;grind
  · apply a.left.right.cancel;grind
  apply a.right.cancel;grind

end Roots
end Sel05
