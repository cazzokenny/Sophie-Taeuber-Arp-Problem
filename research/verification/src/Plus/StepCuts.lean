import Plus.StepLocal
import Plus.TrapShape
open Poly Peel
namespace Guill05
set_option maxHeartbeats 1400000

inductive Shape where
  | box (short long : Rat)
  | trap (height : Rat)
  deriving DecidableEq

def rect (a b : Rat) := Shape.box (min a b) (max a b)

inductive Cell where
  | box (w r : Rat)
  | trap (u r : Rat)

def Cell.area : Cell → Rat
  | .box w r => 2*w*r
  | .trap u r => u*(2*r-u)

def Good : Cell → Prop
  | .box w r => 0<w ∧ 0<r
  | .trap u r => 0<u ∧ u<r

/-- A triangular child always leaves a triangular descendant after each
allowed chord. Keep just that path, even for a cut producing a pentagon. -/
inductive Triangle (p : Nat) : Rat → Prop where
  | leaf {s : Rat} (pos : 0<s) (unit : p*s^2=6) : Triangle p s
  | chord {s t : Rat} (pos : 0<t) (lt : t<s) (next : Triangle p t) : Triangle p s

/-- Dimensions are in a local pair of lattice directions at 60 degrees.
A trapezoid has bases r and r-u. The two non-base directions correspond
by the reflection y ↦ r-x-y. A triangle branch is an overapproximation
with no inhabitants at the primes used below. -/
inductive Cut (p : Nat) : Cell → List Shape → Prop where
  | box {w r : Rat} (a : 0<w) (b : 0<r) (e : p*w*r=3) :
      Cut p (.box w r) [rect w r]
  | trap {u r : Rat} (a : 0<u) (b : u<r) (e : p*u*(2*r-u)=6) :
      Cut p (.trap u r) [.trap u]
  | col {u v r ts us} (f : Cut p (.box u r) ts) (g : Cut p (.box v r) us) :
      Cut p (.box (u+v) r) (ts++us)
  | row {u v w ts us} (f : Cut p (.box w u) ts) (g : Cut p (.box w v) us) :
      Cut p (.box w (u+v)) (ts++us)
  | diag {u r s w h : Rat} {ts us} (a : u=w ∧ r+s=h+w ∨ u=h ∧ r+s=w+h)
      (f : Cut p (.trap u r) ts) (g : Cut p (.trap u s) us) :
      Cut p (.box w h) (ts++us)
  | leg {u r d ts us} (f : Cut p (.box u d) ts) (g : Cut p (.trap u r) us) :
      Cut p (.trap u (r+d)) (ts++us)
  | bases {u v r ts us} (f : Cut p (.trap u r) ts) (g : Cut p (.trap v (r-u)) us) :
      Cut p (.trap (u+v) r) (ts++us)
  | tri {c s ts} (e : Triangle p s) : Cut p c ts

variable {p : Nat} {w r u s v : Rat} {c : Cell} {ts : List Shape}
theorem Triangle.impossible (hp : IsPrime p) (lp : 11≤p) (e : Triangle p s) : False := by
  induction e with
  | @leaf s l a => exact Trap.noTriangle hp lp ⟨1,s,by omega,by omega,l,by simpa using a⟩
  | chord _ _ _ h => exact h

theorem Cut.measure (hp : IsPrime p) (lp : 11≤p) (f : Cut p c ts) :
    Good c ∧ 0<ts.length ∧ p*c.area=6*(ts.length:Rat) := by
  induction f with
  | box a b e => exact ⟨⟨a,b⟩,by simp,by simp [Cell.area];grind⟩
  | trap a b e => exact ⟨⟨a,b⟩,by simp,by simp [Cell.area];grind⟩
  | tri e => exact False.elim (e.impossible hp lp)
  | diag h _ _ x y =>
    simp only [Good,Cell.area,List.length_append,Rat.natCast_add] at x y ⊢
    rcases h with ⟨e,k⟩|⟨e,k⟩ <;> grind
  | col _ _ x y | row _ _ x y | leg _ _ x y | bases _ _ x y =>
    simp only [Good,Cell.area,List.length_append,Rat.natCast_add] at x y ⊢
    grind

theorem rect_symm (x y : Rat) : rect x y=rect y x := by
  unfold rect; simp only [Rat.min_def,Rat.max_def];split <;> split <;> grind

theorem trap_unique (h : 0<u) (a : p*u*(2*r-u)=6) (b : p*u*(2*s-u)=6)
    (lp : 11≤p) : r=s :=
  canc (Rat.mul_pos (Rat.natCast_pos.mpr (show 0<p by omega)) h) (by grind)

def Realizes (p n : Nat) (w r : Rat) := ∃ ts : List Shape, Cut p (.box w r) ts ∧ ts.Nodup ∧ ts.length=n
def Has (p n : Nat) := 2≤n ∧ ∃ w r, Realizes p n w r
def Fits (p n : Nat) := 2≤n ∧ ∃ w r, Realizes p n w r ∧ w+r≤2
def Minimum (P : Nat → Prop) (n : Nat) := P n ∧ ∀ m, P m → n≤m
end Guill05
