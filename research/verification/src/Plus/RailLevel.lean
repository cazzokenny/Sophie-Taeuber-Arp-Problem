import Plus.RailBounds
open Poly Poly.Edge Contact Fork
open Two20
namespace Rail20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z : Int} {ps : List Box} {q C D : Box}

variable (H : Setting p s k t ps C D)
include H

def Point (q : Box) (x z : Int) := q.a≤x ∧ x≤q.b ∧ q.e≤z ∧ z≤q.f ∧ q.c≤z-x ∧ z-x≤q.d

theorem frozenX (m : q∈ps) (v : ¬moves q) (h : Point q x z) (j : Point q (x+1) z) :
    rank s k t ps (x+1) z=rank s k t ps x z := by
  have l := limits H.g m
  have ok := H.g.ok _ m
  unfold Point at h j
  rw [incX (by omega)]
  by_cases o : z<q.f
  · rw [fixedH H.g m v (by simp only [Box.has,below];omega)];omega
  have a := dominated (f:=horiz x z) (c:=above x (z-1)) ps (by
    intro y;simp only [horiz,Box.ind,Box.has,above,below,alongX];grind)
  have b := a.2.2 q m (if_pos (by simp only [Box.has,above];unfold Box.ok at ok;omega))
  rw [H.g.cover,horiz,if_neg (show ¬alongX q from fun f => v (.inl f))] at b
  unfold P;unfold Box.ind at b;split at b <;> omega

theorem frozenZ (m : q∈ps) (v : ¬moves q) (h : Point q x z) (j : Point q x (z+1)) :
    rank s k t ps x (z+1)=rank s k t ps x z := by
  have l := limits H.g m
  have ok := H.g.ok _ m
  unfold Point at h j
  rw [incZ H (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  by_cases o : x<q.b
  · rw [fixedV H.g m v (by simp only [Box.has,above];omega)];omega
  have a := dominated (f:=vert x z) (c:=below (x-1) z) ps (by
    intro y;simp only [vert,Box.ind,Box.has,above,below,alongZ];grind)
  have b := a.2.2 q m (if_pos (by simp only [Box.has,below];unfold Box.ok at ok;omega))
  rw [H.g.cover,vert,if_neg (show ¬alongZ q from fun f => v (.inr f))] at b
  unfold Q;unfold Box.ind at b;split at b <;> omega

theorem level (m : q∈ps) (v : ¬moves q) (h : Point q x z) :
    rank s k t ps x z=rank s k t ps q.a q.e := by
  suffices w : ∀ n : Nat,∀ i j : Int,Point q i j → i-q.a+j-q.e≤n →
      rank s k t ps i j=rank s k t ps q.a q.e by
    exact w (x-q.a+z-q.e).toNat x z h (by omega)
  have a := H.g.ok _ m;unfold Box.ok at a
  intro n
  induction n with
  | zero =>
    intro i j t b;unfold Point at t;congr 1 <;> omega
  | succ n ih =>
    intro i j r b
    unfold Point at r
    by_cases u : i=q.a ∧ j=q.e
    · rw [u.1,u.2]
    by_cases d : q.a<i ∧ j-i<q.d
    · have w : Point q (i-1) j := by unfold Point;omega
      have l := frozenX H m v w (by unfold Point;omega)
      rw [show i-1+1=i by omega] at l
      exact l.trans (ih _ _ w (by omega))
    have w : Point q i (j-1) := by unfold Point;omega
    have l := frozenZ H m v w (by unfold Point;omega)
    rw [show j-1+1=j by omega] at l
    exact l.trans (ih _ _ w (by omega))

omit H in
theorem off (e : exceptions ps=[C,D]) (g : EqualGrid s p ps) :
    ¬moves C ∧ ¬moves D := by
  have f (q : Box) (a : q∈exceptions ps) : ¬moves q := by
    have b := List.mem_filter.mp a
    have j : ¬para q := by simpa using b.2
    exact fun v => j ((sortBox (g.ok _ b.1)).mpr (.inl v))
  exact ⟨f C (by rw [e];simp),f D (by rw [e];simp)⟩

theorem anchors : rank s k t ps C.a C.e=t ∧ rank s k t ps D.a D.e=t := by
  have a := (inPair H.e).1;have b := (inPair H.e).2
  have f := off H.e H.g;have c := H.g.ok _ a;have d := H.g.ok _ b
  have l := H.left;have r := H.right;have u := H.cap.pos;have h := H.g.side
  have j := H.Cx;have w := H.Cz;have i := H.Dx;have n := H.Dz
  have o := H.top;have y := H.base
  unfold Box.ok at c d
  have x := level H a f.1 (x:=t-s) (z:=t) (by unfold Point;omega)
  have z := level H b f.2 (x:=t) (z:=t-s) (by unfold Point;omega)
  rw [outsideLeft H l (by omega)] at x
  have m := outsideRight H (z:=t-s) (by omega) (by omega)
  rw [rightEdge H (by omega) (by omega),show t-s+s=t by omega] at m
  unfold ramp at m x;omega
end Rail20
