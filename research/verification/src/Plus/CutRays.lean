import Plus.CutSlice
import Plus.CutRows
import Plus.CutTotals
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable (B : Bands p s k ps C D L R)
include B


theorem leftFlow (a : -s≤y) (b : y<s) (l : firstX s y≤x) (h : x<firstX s y+L ∨ (0≤y ∧ x=firstX s y+L)) :
    Q ps x (x+y)=(if y<0 then 1 else 0) := by
  have f := occupiedU B a b
  have g := occupiedV B (y:=y+1) (by omega) (by omega)
  have := f.ends
  have := f.startRun l (by omega)
  have := g.startRun (x:=x) (by unfold firstX at *;omega) (by unfold firstX at *;omega)
  have := slide B.toData (x:=x) (by omega) (by omega) y
  unfold firstX at *;split <;> omega

theorem rightFlow (a : -s≤y) (b : y<s) (l : lastX s y-R≤x) (h : x<lastX s y) :
    Q ps x (x+y)=(if y<0 then 0 else 1) := by
  have f := occupiedU B a b
  have g := occupiedV B (y:=y+1) (by omega) (by omega)
  have := f.ends
  have := f.endRun l (by omega)
  have := g.endRun (x:=x) (by unfold lastX at *;omega) (by unfold lastX at *;omega)
  have := endShift B.toData y
  have := slide B.toData (x:=x) (by omega) (by omega) y
  unfold lastX at *;split <;> omega

theorem xFlow (m : q∈ps) (v : alongX q) (h : q.has (above x z)) : Q ps x z=0 := by
  have d : ¬alongZ q := by
    have := B.g.ok _ m;unfold Box.ok at this;unfold alongX at v;unfold alongZ;omega
  have a := dominated (f:=vert x z) (c:=above x z) ps (by
    intro r;simp only [vert,Box.ind];grind)
  have b := a.2.2 q m (if_pos h)
  rw [B.g.cover,vert,if_neg d] at b
  unfold Q;unfold Box.ind at b;split at b <;> omega

theorem zFlow (m : q∈ps) (v : alongZ q) (h : q.has (above x z)) : 0<Q ps x z := by
  apply aggPos (f:=vert x z) m (by intro t;unfold vert Box.ind;grind)
  rw [vert,if_pos v,Box.ind,if_pos h]

/-- Each exterior ray forces a direction. A tile extending across height
zero must avoid the lower arm of one type and the upper arm of the other. -/
theorem forceX (m : q∈ps) (v : alongX q) :
    (q.c<0 → L-s≤q.e) ∧ (0<q.d → q.f≤s-R) := by
  have l := limits B.g m
  have o := B.g.ok _ m;unfold Box.ok at o
  have w := v;unfold alongX at w
  constructor
  · intro i
    by_cases z : L-s≤q.e
    · exact z
    have a := leftFlow B (y:=q.c) (x:=q.a) (by omega) (by omega)
      (by unfold firstX;omega) (by unfold firstX;omega)
    rw [if_pos i,xFlow B m v (by simp only [Box.has,above];omega)] at a
    omega
  intro i
  by_cases z : q.f≤s-R
  · exact z
  have f := occupiedU B (y:=q.d-1) (by omega) (by omega)
  have g := occupiedV B (y:=q.d) (by omega) (by omega)
  have := f.endRun (x:=q.b) (by unfold lastX;omega) (by unfold lastX;omega)
  have := g.endRun (x:=q.b-1) (by unfold lastX;omega) (by unfold lastX;omega)
  have u := endShift B.toData (q.d-1)
  have a := slide B.toData (x:=q.b-1) (by omega) (by omega) (q.d-1)
  have b := (Path20.next (s:=s) (x:=q.b-1) (by omega) ps (q.d-1)).1
  rw [show q.b-1+1=q.b by omega,visited B.toData m (.inl v) (by simp only [Box.has,above];omega)] at b
  rw [show q.d-1+1=q.d by omega] at u a
  rw [xFlow B m v (by simp only [Box.has,above];omega)] at a
  unfold lastX at *;omega

theorem forceZ (m : q∈ps) (v : alongZ q) :
    (0<q.d → L-s≤q.a) ∧ (q.c<0 → q.b≤s-R) := by
  have l := limits B.g m
  have o := B.g.ok _ m;unfold Box.ok at o
  have w := v;unfold alongZ at w
  constructor
  · intro i
    by_cases z : L-s≤q.a
    · exact z
    have a := leftFlow B (y:=q.d-1) (x:=q.a+1) (by omega) (by omega)
      (by unfold firstX;omega) (by unfold firstX;omega)
    rw [if_neg (by omega)] at a
    have := zFlow B (x:=q.a+1) (z:=q.e) m v (by simp only [Box.has,above];omega)
    rw [show q.a+1+(q.d-1)=q.e by omega] at a
    omega
  intro i
  by_cases z : q.b≤s-R
  · exact z
  have a := rightFlow B (y:=q.c) (x:=q.b-1) (by omega) (by omega)
    (by unfold lastX;omega) (by unfold lastX;omega)
  rw [if_pos i] at a
  have := zFlow B (x:=q.b-1) (z:=q.b-1+q.c) m v (by simp only [Box.has,above];omega)
  omega
end Cut20
