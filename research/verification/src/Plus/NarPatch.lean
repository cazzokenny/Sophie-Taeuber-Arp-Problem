import Plus.NarTheorem
namespace Patch15
open Narrow
set_option maxHeartbeats 1900000

/-- The first key is half the perimeter. A strict trapezoid has a unique
    pair of parallel sides, and their difference is its height. -/
inductive Key where
  | box (half : Int)
  | trap (height : Int)
  | five
  deriving DecidableEq

structure Box where
  x : Int
  y : Int
  deriving DecidableEq

def Box.area (b : Box) := b.x*b.y
def Box.key (b : Box) := Key.box (b.x+b.y)

def Join (a b c : Box) : Prop :=
  (a.x=b.x+c.x ∧ a.y=b.y ∧ a.y=c.y) ∨
  (a.y=b.y+c.y ∧ a.x=b.x ∧ a.x=c.x)
instance (a b c : Box) : Decidable (Join a b c) := by unfold Join;infer_instance

/-- Y at (s,t), ending on the bottom, right and left sides.
    The three terms are the lower-left trapezoid, lower-right box
    and the pentagon above them. -/
def Tip (A : Int) (b : Box) (s t : Int) :=
  0<s ∧ s<b.x ∧ 0<t ∧ s+t<b.y ∧ s*(s+2*t)=2*A ∧ (b.x-s)*t=A ∧ b.area=3*A
instance (A : Int) (b : Box) (s t : Int) : Decidable (Tip A b s t) := by unfold Tip;infer_instance
def finish (b : Box) (s t : Int) := [Key.trap s,Key.box (b.x-s+t),Key.five]

inductive Tiles (A : Int) : Box → List Key → Prop where
  | one {b} (h : 0<b.x) (v : 0<b.y) (e : b.area=A) : Tiles A b [b.key]
  | join {a b c ts us} (d : Join a b c)
      (f : Tiles A b ts) (g : Tiles A c us) : Tiles A a (ts++us)
  | tip {b s t} (h : Tip A b s t) : Tiles A b (finish b s t)

theorem Tiles.size {A : Int} {b : Box} {ts : List Key} (u : Tiles A b ts) :
    0<b.x ∧ 0<b.y ∧ b.area=ts.length*A := by
  induction u with
  | one h v e => exact ⟨h,v,by simp [e]⟩
  | tip h =>
    unfold Tip at h
    refine ⟨by omega,by omega,?_⟩
    simp [finish];exact h.2.2.2.2.2.2
  | join d _ _ i j =>
    rw [List.length_append,Int.natCast_add]
    unfold Box.area at *
    rcases d with d|d <;> exact ⟨by omega,by omega,by grind⟩

/-- Complete the residual part by one unit trapezoid. -/
inductive Sector (A w r : Int) : List Key → Prop where
  | leg {b : Box} {ts} (h : b.x=w) (d : w<r-b.y)
      (e : w*(2*(r-b.y)-w)=2*A) (g : Tiles A b ts) :
      Sector A w r (Key.trap w::ts)

theorem Sector.count {A w r : Int} {ts : List Key} (u : Sector A w r ts) :
    w*(2*r-w)=2*(ts.length:Int)*A := by
  cases u with
  | leg h _ e g =>
    have t := g.size.2.2
    unfold Box.area at t
    rw [List.length_cons,Int.natCast_add,Int.natCast_one]
    grind
end Patch15
