import Plus.NarSharp
import Plus.LinkArms
import Plus.RowGrid
import Plus.Dilate
namespace Lattice15
open Poly Poly.Edge Shapes10 Patch15
set_option maxHeartbeats 2200000
variable {p q : Poly.Box} {x y w h r a b A : Int}

def spans (p : Poly.Box) := X p+Y p+Z p

theorem equalSpans (g : Cong p q) : spans p=spans q := by
  induction g with
  | refl => rfl
  | move => simp only [spans,X,Y,Z,Poly.move];omega
  | turn => simp only [spans,X,Y,Z,Poly.turn];omega
  | mirror => simp only [spans,X,Y,Z,Poly.mirror];omega
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j

def label (p : Poly.Box) : Key :=
  if sides p=5 then .five else
  if (lengthDiff p).natAbs=0 then .box (spans p/2) else .trap (lengthDiff p).natAbs

theorem invariant (g : Cong p q) : label p=label q := by
  unfold label
  rw [Rows35.sideCount g,Rows35.magnitude g,equalSpans g]

def rect (x y w h : Int) : Poly.Box := ⟨x,x+w,y,y+h,x+y,x+y+w+h⟩
def trap (x y w r : Int) : Poly.Box := ⟨x,x+w,y,y+r,x+y,x+y+r⟩
def pent (x y w h a b : Int) : Poly.Box := ⟨x,x+w,y+b,y+h,x+y+a+b,x+y+w+h⟩

theorem rectangle (x y : Int) (l : 0<w) (t : 0<h) :
    (rect x y w h).ok ∧ (rect x y w h).area=2*(w*h) ∧ label (rect x y w h)=.box (w+h) := by
  refine ⟨by simp only [Poly.Box.ok,rect];omega,by simp only [rect,Poly.Box.area];grind,?_⟩
  unfold label
  rw [Cut20.countBits]
  simp only [Cut20.bit,rect,lengthDiff,J,Int.one_mul,spans,X,Y,Z]
  grind

theorem trapezoid (x y : Int) (l : 0<w) (t : w<r) :
    (trap x y w r).ok ∧ (trap x y w r).area=w*(2*r-w) ∧ label (trap x y w r)=.trap w := by
  refine ⟨by simp only [Poly.Box.ok,trap];omega,by simp only [trap,Poly.Box.area];grind,?_⟩
  have m : sides (trap x y w r)≠5 := by
    rw [Cut20.countBits];simp only [trap,Cut20.bit];grind
  have a : (lengthDiff (trap x y w r)).natAbs=w.toNat := by
    simp only [lengthDiff,J,Int.one_mul,trap];omega
  rw [label,if_neg m,a,if_neg (by omega : w.toNat≠0),Int.toNat_of_nonneg (by omega)]

theorem pentagon (x y : Int) (s : 0<a) (t : a<w) (d : a+b<h) :
    (pent x y w h a b).ok ∧ (pent x y w h a b).area=2*w*(h-b)-a^2 ∧
    label (pent x y w h a b)=.five := by
  refine ⟨by simp only [Poly.Box.ok,pent];omega,by simp only [pent,Poly.Box.area];grind,?_⟩
  unfold label
  rw [Cut20.countBits]
  simp only [Cut20.bit,pent];grind
end Lattice15
