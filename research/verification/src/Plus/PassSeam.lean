import Plus.PassRows
open Poly Poly.Edge Contact Fork
open Two20
open Rail20
namespace Path20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w : Int} {ps : List Box} {q C D : Box}

variable (H : Data p s k ps C D)
include H

theorem seams (x y : Int) :
    agg (visit (below x (x+y))) ps-agg (visit (above x (x+y))) ps=
      (if y=s then interval (-s) 0 x else 0)-(if y= -s then interval 0 s x else 0)-
      (if y=C.d then interval C.a (C.a+k) x else 0)+
      (if y=D.c then interval (D.b-k) D.b x else 0) := by
  have f : C.ind (below x (x+y))-C.ind (above x (x+y))=
      if y=C.d then interval C.a (C.a+k) x else 0 := by
    have := H.cap.south;have := H.cap.top
    have a := H.g.ok _ (inPair H.e).1;unfold Box.ok at a
    simp only [Box.ind,Box.has,below,above,interval];grind
  have g : D.ind (below x (x+y))-D.ind (above x (x+y))=
      -(if y=D.c then interval (D.b-k) D.b x else 0) := by
    have := H.cap.north;have := H.cap.bottom
    have a := H.g.ok _ (inPair H.e).2;unfold Box.ok at a
    simp only [Box.ind,Box.has,below,above,interval];grind
  have v : (hex s).ind (below x (x+y))-(hex s).ind (above x (x+y))=
      (if y=s then interval (-s) 0 x else 0)-(if y= -s then interval 0 s x else 0) := by
    have := H.g.side;simp only [Box.ind,Box.has,below,above,hex,interval];grind
  have d := gridCurl H.g H.e x (x+y);rw [v,f,g] at d
  rw [←(pieces ps H.g.ok x (x+y)).1,←(pieces ps H.g.ok x (x+y)).2];omega

theorem bounds :
    -s<C.d ∧ C.d≤s ∧ -s≤D.c ∧ D.c<s ∧
    -s≤C.a ∧ C.a+k≤s ∧ -s≤D.b-k ∧ D.b≤s := by
  have v := limits H.g (inPair H.e).1;have u := limits H.g (inPair H.e).2
  have i := H.g.ok _ (inPair H.e).1;have j := H.g.ok _ (inPair H.e).2
  have := H.cap.top;have := H.cap.bottom;unfold Box.ok at i j;omega

omit H in
theorem clipStep (d : 0<k) (a x : Int) :
    clip a k (x+1)=clip a k x+interval a (a+k) x := by
  unfold clip interval;split <;> omega

theorem totalShift (a : -s≤x) (y : Int) :
    V ps s y x-U ps s y x=
      (if y=s then clip (-s) s x else 0)-(if y= -s then clip 0 s x else 0)-
      (if y=C.d then clip C.a k x else 0)+(if y=D.c then clip (D.b-k) k x else 0) := by
  have o := H.g.side;have i := H.cap.pos;have := bounds H
  let d := fun n => (if y=s then clip (-s) s n else 0)-(if y= -s then clip 0 s n else 0)-
      (if y=C.d then clip C.a k n else 0)+(if y=D.c then clip (D.b-k) k n else 0)
  have h := span (f:=fun j => V ps s y j-U ps s y j-d j) a (by
    intro j v _
    dsimp only
    rw [(next v ps y).1,(next v ps y).2]
    have m := seams H j y
    unfold d;rw [clipStep o,clipStep o,clipStep i,clipStep i,
      show -s+s=0 by omega,show 0+s=s by omega,show D.b-k+k=D.b by omega]
    grind)
  dsimp only at h
  have r : d (-s)=0 := by unfold d clip;grind
  rw [(firstRow ps s y).1,(firstRow ps s y).2,r] at h
  change _=d x;omega

theorem middle (a : -s<y) (b : y<s) (c : y≠C.d) (d : y≠D.c)
    (l : -s≤x) : U ps s y x=V ps s y x := by
  have f := totalShift H l y;rw [if_neg (by omega),if_neg (by omega),if_neg c,if_neg d] at f
  omega

theorem extremes (a : -s≤x) :
    U ps s s x=0 ∧ V ps s (-s) x=0 := by
  have u := span (f:=U ps s s) a (by
    intro j w _;rw [(next w ps s).1]
    have i := bits H (above j (j+s))
    have e : (hex s).ind (above j (j+s))=0 := if_neg (by simp only [Box.has,above,hex];omega)
    omega)
  have v := span (f:=V ps s (-s)) a (by
    intro j w _;rw [(next w ps (-s)).2]
    have i := bits H (below j (j+ -s))
    have e : (hex s).ind (below j (j+ -s))=0 := if_neg (by simp only [Box.has,below,hex];omega)
    omega)
  exact ⟨u.trans (firstRow ps _ _).1,v.trans (firstRow ps _ _).2⟩
end Path20
