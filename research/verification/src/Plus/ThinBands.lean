import Plus.Means
open Contact Poly Peel
namespace Thin
set_option maxHeartbeats 600000
/-- A three-direction convex tile in normalized coordinates. The upper
line changes from horizontal to slope -2δ at u and the lower line
from slope -2δ to horizontal at v. End switches include missing sides. -/
structure Tile where
  l : Rat
  r : Rat
  u : Rat
  v : Rat
  bottom : Rat
  top : Rat
  weight : Nat

def Tile.ok (a : Tile) (δ : Rat) :=
  0≤a.l ∧ a.l<a.r ∧ a.r≤1 ∧ a.l≤a.u ∧ a.u≤a.r ∧ a.l≤a.v ∧ a.v≤a.r ∧
  0<a.weight ∧ a.weight=(a.r-a.l)*(a.top-a.bottom)-δ*((a.r-a.u)^2+(a.v-a.l)^2)

def Tile.lower (a : Tile) (δ x : Rat) :=
  if a.l≤x ∧ x<a.r then a.bottom+2*δ*max (a.v-x) 0 else 0
def Tile.upper (a : Tile) (δ x : Rat) :=
  if a.l≤x ∧ x<a.r then a.top-2*δ*max (x-a.u) 0 else 0
def Tile.para (a : Tile) :=
  (a.u=a.l ∧ a.v=a.r) ∨ (a.u=a.r ∧ a.v=a.l)

def Tile.project (δ : Rat) (a : Tile) : Band :=
  ⟨a.l,min a.u a.v,max a.u a.v,a.r,a.top-a.bottom-2*δ*(a.v-a.l),a.weight⟩

variable {a : Tile} {δ : Rat}
theorem projected (h : a.ok δ) : (a.project δ).valid δ ∧
    ((a.project δ).flat ↔ a.para) := by
  unfold Tile.ok at h
  simp only [Tile.project,Band.valid,Band.flat,Tile.para]
  by_cases w : a.u≤a.v
  · rw [show min a.u a.v=a.u by grind,show max a.u a.v=a.v by grind];grind
  rw [show min a.u a.v=a.v by grind,show max a.u a.v=a.u by grind];grind

theorem sectionArea (h : a.ok δ) (x : Rat) :
    (a.project δ).column δ x=a.upper δ x-a.lower δ x := by
  have z : a.l<a.r ∧ a.l≤a.u ∧ a.u≤a.r ∧ a.l≤a.v ∧ a.v≤a.r := by unfold Tile.ok at h;grind
  have e : ∀ i j : Rat, ramp i x+ramp j x=ramp (min i j) x+ramp (max i j) x := by
    intro i j;grind
  have f := e a.u a.v
  clear e
  have g : ramp a.v x-ramp x a.v=x-a.v := by unfold ramp;grind
  have g1 := congrArg (fun q : Rat => q*δ) g;dsimp only at g1
  have f1 := congrArg (fun q : Rat => q*δ) f;dsimp only at f1
  simp only [Band.column,Band.last,Tile.project,Tile.upper,Tile.lower,step]
  by_cases k : x<a.l
  · have b : ramp a.l x=0 ∧ ramp a.r x=0 ∧ ramp (min a.u a.v) x=0 ∧ ramp (max a.u a.v) x=0 := by
      unfold ramp;grind
    rw [b.1,b.2.1,b.2.2.1,b.2.2.2];grind
  by_cases t : x<a.r
  · rw [show ramp a.l x=x-a.l by unfold ramp;grind,show ramp a.r x=0 by unfold ramp;grind]
    rw [show max (x-a.u) 0 = ramp a.u x from rfl,show max (a.v-x) 0 = ramp x a.v from rfl]
    grind
  have b : ramp a.l x=x-a.l ∧ ramp a.r x=x-a.r ∧
      ramp (min a.u a.v) x=x-min a.u a.v ∧ ramp (max a.u a.v) x=x-max a.u a.v := by
    unfold ramp;grind
  rw [b.1,b.2.1,b.2.2.1,b.2.2.2];grind

theorem boardArea (k : Nat) (δ x : Rat) :
    (board k δ).column δ x=if 0≤x ∧ x<1 then k+δ-2*δ*x else 0 := by
  simp only [Band.column,Band.last,board,step,ramp]
  grind
end Thin
