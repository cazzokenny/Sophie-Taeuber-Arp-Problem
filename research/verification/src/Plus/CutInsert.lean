import Plus.CutSpace
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}


/-- In the chosen orientation all four non-horizontal sides of each
pentagon are present. The common length of the remaining side is k. -/
def StrictCaps (C D : Box) (k : Int) :=
  k<C.b-C.a ∧ k<C.f-C.e ∧ k<D.b-D.a ∧ k<D.f-D.e

structure Insertion (p : Nat) (s k u : Int) (C D : Box) : Prop where
  least : 11≤p
  long : s≤2*u
  size : (p:Int)*k*u=s^2
  height : D.c-C.d=2*u
  horiz : D.b-k-C.a= -u
  diag : C.f-k-D.e= -u

variable (H : Data p s k ps C D)
include H

theorem shortOfTop (f : StrictCaps C D k) (I : Insertion p s k u C D) (e : L+R+k=s)
    (g : inner s L R D) (h : Touch s L R ps q C.a C.d) : q.d<s := by
  have a := H.cap.top;have b := H.cap.pos
  have e1 := I.horiz;have e2 := I.diag
  have := widthLimit I.least H.g.side b I.long I.size
  obtain ⟨_,v,h,l,r⟩ := h
  unfold StrictCaps at f;unfold inner at g h;simp only [leftAt,rightAt] at l r
  by_cases j : alongX q
  · rw [if_pos j] at r;unfold alongX at j;omega
  rw [if_neg j] at l
  have z := Or.resolve_left v j;unfold alongZ at z;omega

theorem different {q' : Box} (I : Insertion p s k u C D)
    (h : Touch s L R ps q C.a C.d) (a : q.c=C.d)
    (g : Touch s L R ps q' (D.b-k) D.c) (b : q'.d=D.c) : q≠q' := by
  intro f;subst q'
  have e1 := I.horiz;have e2 := I.diag;have e3 := I.height
  have c := H.cap.top;have d := H.cap.bottom;have p1 := H.cap.pos
  obtain ⟨m,v,_,l,r⟩ := h
  obtain ⟨_,_,_,x,z⟩ := g
  have w : u-k<breadth q := by
    simp only [leftAt,rightAt] at l r x z;unfold breadth;split <;> grind
  have := separateEnds I.least H.g.side p1 I.long I.size w (z:=q.d-q.c) (by omega)
  have := (moverArea H m v).2;omega

theorem adjacent (I : Insertion p s k u C D) (f : StrictCaps C D k)
    (g : (topRank ps s C=t ∧ baseRank ps s k D=t+k) ∨
      (topRank ps s C=t+k ∧ baseRank ps s k D=t)) : False := by
  have := bounds H;have := H.cap.pos;have := H.g.side
  have v := I.height;have w := I.long
  have d : C.d<D.c := by omega
  have B := insertBands H d rfl rfl g (by omega)
  obtain ⟨h,j⟩ := innerCaps B
  have a : topRank ps s C-s<C.f-k ∧ C.a+k<topRank ps s C ∧
      baseRank ps s k D-s<D.b-k ∧ D.e+k<baseRank ps s k D := by
    unfold inner at h j;unfold StrictCaps at f
    rcases g with ⟨x,y⟩|⟨x,y⟩
    · have := adjacentBounds H d x y;omega
    have := reverseBounds H d x y;omega
  obtain ⟨q,l,b⟩ := touchC B (by omega) d rfl a.1 a.2.1
  obtain ⟨q',r,c⟩ := touchD B (by omega) d rfl a.2.2.1 a.2.2.2
  have u1 := different H I l b r c
  have u2 := shortOfTop H f I (by omega) j l
  exact noDouble B d (by omega) w v I.size l.1 l.2.1 l.2.2.1 r.1 r.2.1 r.2.2.1 u1 u2 (by omega)

theorem coincident (I : Insertion p s k u C D) (f : StrictCaps C D k)
    (g : topRank ps s C=baseRank ps s k D) : False := by
  have := bounds H;have := H.cap.pos;have := H.g.side
  have v := I.height;have w := I.long
  have d : C.d<D.c := by omega
  have B := insertBands H (t:=topRank ps s C) (E:=0) d rfl rfl (.inl ⟨rfl,by omega⟩) (by omega)
  have h := (innerCaps B).1
  unfold inner at h;unfold StrictCaps at f
  obtain ⟨q,l,_⟩ := touchC B (by omega) d rfl (by omega) (by omega)
  exact noSingle B d (by omega) v I.size l.1 l.2.1 l.2.2.1

theorem excludeInsert (a : (p:Int)=3*m+2) (f : StrictCaps C D k)
    (g : InsertCase s k p ps C D) : False := by
  obtain ⟨u,b,c,z,d,h,j,q⟩ := g
  have := H.g.side;have := H.l.lower
  have r := H.l.prime.2 2 (by omega) (by omega)
  have I : Insertion p s k u C D := ⟨by omega,b,z,by omega,h,j⟩
  obtain ⟨_,_,e,l⟩ := cutCounts H (by omega)
  rw [←e,←l] at q
  rcases q with t|t|t
  · exact coincident H I f t
  · exact adjacent H I f (.inl ⟨rfl,t.symm⟩)
  exact adjacent H I f (.inr ⟨t.symm,rfl⟩)
end Cut20
