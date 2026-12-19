import Plus.CutRuns
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}


def Touch (s L R : Int) (ps : List Box) (q : Box) (x y : Int) :=
  q∈ps ∧ moves q ∧ inner s L R q ∧ leftAt q y≤x ∧ x<rightAt q y

theorem gateStart (g : Gate s k a F G) : F (a+1)=F a+1 := by
  have h := g.removed (i:=F a) (by omega) (by have := g.pos;omega)
  simpa using h.after

variable (B : Bands p s k ps C D L R)
include B

theorem touchC (a : C.d<0) (d : C.d<D.c) (j : topRank ps s C=i)
    (l : i-s<C.f-k) (r : C.a+k<i) : ∃ q,Touch s L R ps q C.a C.d ∧ q.c=C.d := by
  have h := bounds B.toData;have z := B.g.side;have o := B.cap.pos;have w := B.cap.top
  have u := gateStart (thresholds B.toData B.apart).1
  have t := (cutCounts B.toData d).1
  have f := B.cLeft;have g := B.cRight
  unfold topRank at j
  rw [high,if_neg (by omega)] at u t j f g
  rw [(Path20.next (show -s≤C.a by omega) ps C.d).1] at u
  obtain ⟨q,m,v,e⟩ := drawMove (c:=above C.a (C.a+C.d)) (ps:=ps) (by omega)
  obtain ⟨b,c,n,p'⟩ := (sliceU v).mp e
  have i1 := protect (occupiedU B (y:=C.d) (by omega) (by omega)) (runU B.toData m v b c)
    n p' (by omega) (by omega) (by unfold firstX;omega) (by unfold lastX;omega)
  refine ⟨q,⟨m,v,protectAll B m v i1,n,p'⟩,?_⟩
  by_cases i2 : q.c=C.d
  · exact i2
  have y := (inPair B.e).1
  have := B.g.ok _ y;unfold Box.ok at this
  exact (exclusivity B.toData m y (by intro j;subst q;exact (off B.e B.g).1 v)
    ((sliceV v).mpr ⟨by omega,by omega,n,p'⟩) (by simp only [Box.has,below];omega)).elim

theorem touchD (a : 0<D.c) (d : C.d<D.c) (j : baseRank ps s k D=i)
    (l : i-s<D.b-k) (r : D.e+k<i) : ∃ q,Touch s L R ps q (D.b-k) D.c ∧ q.d=D.c := by
  have h := bounds B.toData;have z := B.g.side;have o := B.cap.pos;have w := B.cap.bottom
  have u := gateStart (thresholds B.toData B.apart).2
  have t := (cutCounts B.toData d).2.1
  have f := B.dLeft;have g := B.dRight
  unfold baseRank at j
  rw [low,if_neg (by omega)] at u t j f g
  rw [(Path20.next (show -s≤D.b-k by omega) ps D.c).2] at u
  obtain ⟨q,m,v,e⟩ := drawMove (c:=below (D.b-k) (D.b-k+D.c)) (ps:=ps) (by omega)
  obtain ⟨b,c,n,p'⟩ := (sliceV v).mp e
  have i1 := protect (occupiedV B (y:=D.c) (by omega) (by omega)) (runV B.toData m v b c)
    n p' (by omega) (by omega) (by unfold firstX;omega) (by unfold lastX;omega)
  refine ⟨q,⟨m,v,protectAll B m v i1,n,p'⟩,?_⟩
  by_cases i2 : q.d=D.c
  · exact i2
  have y := (inPair B.e).2
  have := B.g.ok _ y;unfold Box.ok at this
  exact (exclusivity B.toData m y (by intro j;subst q;exact (off B.e B.g).2 v)
    ((sliceU v).mpr ⟨by omega,by omega,n,p'⟩) (by simp only [Box.has,above];omega)).elim
end Cut20
