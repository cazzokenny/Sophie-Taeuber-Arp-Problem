import Plus.CutBands
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable (B : Bands p s k ps C D L R)
include B

theorem immobileX (m : q∈ps) (v : ¬moves q) (h : Point q x z) (j : Point q (x+1) z) :
    safe ps s L R (x+1) z ↔ safe ps s L R x z := by
  have l := limits B.g m
  have ok := B.g.ok _ m
  unfold Point at h j
  apply linkH B (by omega) (by omega) (by omega) (by omega)
  by_cases o : z<q.f
  · rw [fixedH B.g m v (by simp only [Box.has,below];omega)]
  have a := dominated (f:=horiz x z) (c:=above x (z-1)) ps (by
    intro y;simp only [horiz,Box.ind,Box.has,above,below,alongX];grind)
  have b := a.2.2 q m (if_pos (by simp only [Box.has,above];unfold Box.ok at ok;omega))
  rw [B.g.cover,horiz,if_neg (show ¬alongX q from fun f => v (.inl f))] at b
  unfold P;unfold Box.ind at b;split at b <;> omega

theorem immobileZ (m : q∈ps) (v : ¬moves q) (h : Point q x z) (j : Point q x (z+1)) :
    safe ps s L R x (z+1) ↔ safe ps s L R x z := by
  have l := limits B.g m
  have ok := B.g.ok _ m
  unfold Point at h j
  apply linkV B (by omega) (by omega) (by omega) (by omega)
  by_cases o : x<q.b
  · rw [fixedV B.g m v (by simp only [Box.has,above];omega)]
  have a := dominated (f:=vert x z) (c:=below (x-1) z) ps (by
    intro y;simp only [vert,Box.ind,Box.has,above,below,alongZ];grind)
  have b := a.2.2 q m (if_pos (by simp only [Box.has,below];unfold Box.ok at ok;omega))
  rw [B.g.cover,vert,if_neg (show ¬alongZ q from fun f => v (.inr f))] at b
  unfold Q;unfold Box.ind at b;split at b <;> omega

theorem same (m : q∈ps) (v : ¬moves q) (h : Point q x z) :
    safe ps s L R x z ↔ safe ps s L R q.a q.e := by
  suffices w : ∀ n : Nat,∀ i j : Int,Point q i j → i-q.a+j-q.e≤n →
      (safe ps s L R i j ↔ safe ps s L R q.a q.e) by
    exact w (x-q.a+z-q.e).toNat x z h (by omega)
  have a := B.g.ok _ m;unfold Box.ok at a
  intro n
  induction n with
  | zero =>
    intro i j t b;unfold Point at t;rw [show i=q.a by omega,show j=q.e by omega]
  | succ n ih =>
    intro i j r b
    unfold Point at r
    by_cases u : i=q.a ∧ j=q.e
    · rw [u.1,u.2]
    by_cases d : q.a<i ∧ j-i<q.d
    · have w : Point q (i-1) j := by unfold Point;omega
      have l := immobileX B m v w (by unfold Point;omega)
      rw [show i-1+1=i by omega] at l
      exact l.trans (ih _ _ w (by omega))
    have w : Point q i (j-1) := by unfold Point;omega
    have l := immobileZ B m v w (by unfold Point;omega)
    rw [show j-1+1=j by omega] at l
    exact l.trans (ih _ _ w (by omega))


theorem ends : safe ps s L R C.a C.e ∧ safe ps s L R D.a D.e := by
  have u := (inPair B.e).1;have v := (inPair B.e).2
  have a := B.g.ok _ u;have b := B.g.ok _ v
  have c := B.cap.top;have d := B.cap.bottom;have o := B.cap.pos
  have w := bounds B.toData
  have f := off B.e B.g
  unfold Box.ok at a b
  constructor
  · apply (same B u f.1 (x:=C.a) (z:=C.a+C.d) (by unfold Point;omega)).mp
    unfold safe;rw [show C.a+C.d-C.a=C.d by omega]
    have := B.cRight;exact ⟨B.cLeft,by omega⟩
  apply (same B v f.2 (x:=D.b-k) (z:=D.e) (by unfold Point;omega)).mp
  unfold safe;rw [show D.e-(D.b-k)=D.c by omega]
  apply (seam B (by omega) (by omega) (by omega) (by omega)).mpr
  have := B.dRight;exact ⟨B.dLeft,by omega⟩
end Cut20
