import Plus.RectMoved
open Contact Poly Peel
namespace Rect.Slope
set_option maxHeartbeats 1100000
abbrev Tile := Thin.Tile
/-- In normalized coordinates, all ordinary pieces are listed in one of
the two possible frames. Their height coordinates are intercepts, without
any imposed restriction on the region above or below the exceptional tile. -/
def proper (xs : List Box) :=
  ∀ e∈xs, 0≤e.l ∧ e.l<e.r ∧ e.r≤1 ∧ e.b<e.t ∧ e.w*e.h=1
def edge (x : Rat) (f : Rat → Rat) (e : Box) :=
  if e.l≤x ∧ x<e.r then f e.t-f e.b else 0
def down (δ x : Rat) (f : Rat → Rat) := fun z => f (z-2*δ*x)
def outer (k : Nat) (δ x : Rat) := if 0≤x ∧ x<1 then k+δ-2*δ*x else 0
structure Sector (k : Nat) (δ : Rat) (t : Tile) (xs ys : List Box) : Prop where
  wide : 0<δ
  thin : δ<1
  tile : t.ok δ
  unit : t.weight=1
  horiz : proper xs
  tilted : proper ys
  columns : ∀ (x : Rat) (f : Rat → Rat),
    total xs (edge x f)+total ys (edge x (down δ x f))+f (t.upper δ x)-f (t.lower δ x)=
      f (outer k δ x)-f 0

variable {k : Nat} {δ x : Rat} {t : Tile} {xs ys : List Box}
/-- Both vertical sides of a positive integral tile must have positive
length. The third possible parallelogram orientation has neither. -/
theorem both (p : 0<δ) (l : δ<1) (h : t.ok δ) :
    0<t.top-t.bottom-2*δ*(t.v-t.l) ∧ 0<t.top-t.bottom-2*δ*(t.r-t.u) := by
  have p1 : 1≤(t.weight:Rat) := by
    have s : 1≤t.weight := by unfold Thin.Tile.ok at h;omega
    simpa using Rat.natCast_le_natCast.mpr s
  let d := t.r-t.l
  let a := t.r-t.u
  let b := t.v-t.l
  have dd : 0<d ∧ d≤1 := by unfold d;unfold Thin.Tile.ok at h;grind
  have j : d*d≤1 := by
    have := Rat.mul_le_mul_of_nonneg_left dd.2 (show 0≤d by grind);grind
  have eq : (t.weight:Rat)=d*(t.top-t.bottom)-δ*(a^2+b^2) := by
    exact h.2.2.2.2.2.2.2.2
  have f (v z : Rat) (r : (t.weight:Rat)=d*(t.top-t.bottom)-δ*(v^2+z^2)) :
      0<t.top-t.bottom-2*δ*v := by
    have g : (t.weight:Rat)=d*(t.top-t.bottom-2*δ*v)+δ*(d*d)-δ*((d-v)^2+z^2) := by rw [r];grind
    have a1 := Rat.mul_le_mul_of_nonneg_left j (show 0≤δ by grind)
    have sq (w : Rat) : 0≤w^2 := by
      by_cases y : 0≤w
      · have := Rat.mul_nonneg y y;grind
      have := Rat.mul_nonneg (show 0≤ -w by grind) (show 0≤ -w by grind);grind
    have sa := sq (d-v);have sb := sq z
    have h1 := Rat.mul_nonneg (show 0≤δ by grind) (show 0≤(d-v)^2+z^2 by grind)
    by_cases e : 0<t.top-t.bottom-2*δ*v
    · exact e
    have := Rat.mul_nonneg (show 0≤d by grind) (show 0≤ -(t.top-t.bottom-2*δ*v) by grind)
    grind
  exact ⟨f b a (by rw [eq];grind),f a b eq⟩

def variation (x : Rat) (e : Box) := (stamp x e.l 1-stamp x e.r 1)*e.h
theorem edgeJet (x : Rat) (e : Box) (h : e.l<e.r) :
    Thin.Jet x (fun a => edge a id e) 0 (variation x e) := by
  have b := ((Thin.stepJet x e.l).sub (Thin.stepJet x e.r)).scale e.h
  have eq : (fun a => e.h*(Thin.step e.l a-Thin.step e.r a))=(fun a => edge a id e) := by
    funext y;unfold Thin.step edge Box.h;dsimp only [id];grind
  rw [eq,show e.h*(0-0)=0 by grind,Rat.mul_comm e.h] at b;exact b

theorem flatJet (xs : List Box) (h : proper xs) (x : Rat) :
    Thin.Jet x (fun y => total xs (edge y id)) 0 (total xs (variation x)) := by
  induction xs with
  | nil => exact ⟨1,0,by grind,by simp only [nil];intros;grind⟩
  | cons e es ih =>
    have b := (edgeJet x e (h e (by simp)).2.1).add (ih (fun i l => h _ (by simp [l])))
    rw [show (0:Rat)+0=0 by grind] at b;exact b

theorem Sector.special (w : Sector k δ t xs ys) :
    t.l=0 ∧ t.r=1 ∧ t.u=0 ∧ t.v=0 ∧ t.top=t.bottom+1+δ := by
  have spec (x : Rat) (u : 0≤x) (v : x<1) :
      Thin.sign x (t.project δ)= -1 := by
    have m := ((flatJet xs w.horiz x).add (flatJet ys w.tilted x)).add
      (Thin.bandJet δ x (t.project δ))
    have e := m.unique (Thin.bandJet δ x (Thin.board k δ)) (by
      intro z;rw [Thin.sectionArea w.tile,Thin.boardArea]
      have k1 := w.columns z id
      have r : edge z (down δ z id)=edge z id := by
        funext e;unfold edge down;dsimp only [id];grind
      rw [r] at k1;unfold outer at k1;dsimp only [id] at k1;grind)
    have sk : Thin.sign x (Thin.board k δ)= -1 := by unfold Thin.sign Thin.board Thin.step;dsimp;grind
    have d := w.wide
    apply canc (show 0<2*δ by grind)
    rw [sk] at e;grind
  have j := w.tile
  have a := spec 0 (by decide) (by decide)
  have th : t.r=1 := by
    by_cases h : t.r<1
    · have e := spec t.r (by unfold Thin.Tile.ok at j;grind) h
      unfold Thin.sign Thin.step at e;dsimp only [Thin.Tile.project] at e
      unfold Thin.Tile.ok at j;grind
    unfold Thin.Tile.ok at j;grind
  have f : t.l=0 ∧ t.u=0 ∧ t.v=0 := by
    simp only [Thin.sign,Thin.step,Thin.Tile.project] at a
    unfold Thin.Tile.ok at j;grind
  obtain ⟨l,u,v⟩ := f
  refine ⟨l,th,u,v,?_⟩
  have q := w.unit
  unfold Thin.Tile.ok at j
  rw [l,th,u,v,q] at j;grind
#print axioms both
#print axioms Sector.special
end Rect.Slope
