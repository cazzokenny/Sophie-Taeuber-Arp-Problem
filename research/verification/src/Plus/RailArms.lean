import Plus.RailProfile
open Poly Poly.Edge Contact Fork
open Two20
namespace Rail20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z : Int} {ps : List Box} {q C D : Box}

variable (H : Setting p s k t ps C D)
include H

omit H in
theorem aggPos {f : Box → Int} (m : q∈ps) (a : ∀ r,0≤f r) (b : f q=1) :
    0<agg f ps := by
  have u (L : List Box) : 0≤agg f L ∧ (q∈L → 0<agg f L) := by
    induction L with
    | nil => simp [agg]
    | cons r L ih =>
      have := a r
      simp only [agg,List.mem_cons];grind
  exact (u ps).2 m

theorem horizontalRun (l : Large p) (m : q∈ps) (w : alongX q) (a : q.a≤x)
    (b : x<q.b) (c : q.c≤y) (d : y<q.d) :
    x<t-s ∧ 0≤y ∨ t+k≤x ∧ y<0 := by
  let z := x+y+1
  have zz : z=x+y+1 := rfl
  have u := limits H.g m
  unfold alongX at w
  have h : q.has (below x z) := by simp only [Box.has,below];omega
  have v : 0<P ps x z := by
    apply aggPos m (by intro r;simp only [horiz,Box.ind];grind)
    exact (if_pos w).trans (if_pos h)
  have r := rankFormula H l (x:=x) (z:=z) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have t1 := rankFormula H l (x:=x+1) (z:=z) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  rw [incX (by omega)] at t1
  have := H.cap.pos;omega

theorem verticalRun (l : Large p) (m : q∈ps) (w : alongZ q) (a : q.e≤z)
    (b : z<q.f) (c : q.c≤y) (d : y<q.d) :
    z<t-s ∧ y<0 ∨ t+k≤z ∧ 0≤y := by
  let x := z-y
  have xx : x=z-y := rfl
  have u := limits H.g m
  unfold alongZ at w
  have h : q.has (above x z) := by simp only [Box.has,above];omega
  have v : 0<Q ps x z := by
    apply aggPos m (by intro r;simp only [vert,Box.ind];grind)
    exact (if_pos w).trans (if_pos h)
  have j := rankFormula H l (x:=x) (z:=z) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have t1 := rankFormula H l (x:=x) (z:=z+1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  rw [incZ H (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at t1
  have := H.cap.pos;omega

def Core (s k t : Int) (q : Box) :=
  t-s≤q.a ∧ q.b≤t+k ∧ t-s≤q.e ∧ q.f≤t+k
def Arm (s k t : Int) (q : Box) :=
  (alongX q ∧ ((q.b≤t-s ∧ 0≤q.c) ∨ (t+k≤q.a ∧ q.d≤0))) ∨
  (alongZ q ∧ ((q.f≤t-s ∧ q.d≤0) ∨ (t+k≤q.e ∧ 0≤q.c)))

theorem place (l : Large p) (m : q∈ps) :
    (¬moves q ∧ Core s k t q) ∨ Arm s k t q := by
  have u := H.g.ok _ m;unfold Box.ok at u
  have r := H.cap.pos;have h := H.g.side
  by_cases v : moves q
  · right;rcases v with v|v
    · left;refine ⟨v,?_⟩
      have a := horizontalRun H l m v (x:=q.a) (y:=q.c) (by omega) (by omega) (by omega) (by omega)
      have b := horizontalRun H l m v (x:=q.b-1) (y:=q.c) (by omega) (by omega) (by omega) (by omega)
      have c := horizontalRun H l m v (x:=q.a) (y:=q.d-1) (by omega) (by omega) (by omega) (by omega)
      omega
    right;refine ⟨v,?_⟩
    have a := verticalRun H l m v (z:=q.e) (y:=q.c) (by omega) (by omega) (by omega) (by omega)
    have b := verticalRun H l m v (z:=q.f-1) (y:=q.c) (by omega) (by omega) (by omega) (by omega)
    have c := verticalRun H l m v (z:=q.e) (y:=q.d-1) (by omega) (by omega) (by omega) (by omega)
    omega
  exact .inl ⟨v,central H l m v⟩
end Rail20
