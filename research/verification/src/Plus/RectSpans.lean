import Plus.RectFive
open Contact Poly Peel
namespace Rect.Slope
set_option maxHeartbeats 1120000
/-- Relax the horizontal list of Sector to allow the fixed union to be
represented by two boxes of different areas. Widths remain positive. -/
def spans (xs : List Box) := ∀ e∈xs,0≤e.l ∧ e.l<e.r ∧ e.r≤1
theorem relax {xs : List Box} (h : proper xs) : spans xs := by
  intro e he;have := h _ he;grind

structure Columns (k : Nat) (δ : Rat) (t : Tile) (xs ys : List Box) : Prop where
  wide : 0<δ
  thin : δ<1
  tile : t.ok δ
  unit : t.weight=1
  horiz : spans xs
  tilted : proper ys
  columns : ∀ (x : Rat) (f : Rat → Rat),
    total xs (edge x f)+total ys (edge x (down δ x f))+f (t.upper δ x)-f (t.lower δ x)=
      f (outer k δ x)-f 0

variable {k : Nat} {δ x : Rat} {t : Tile} {xs ys : List Box}
theorem spanJet (xs : List Box) (h : spans xs) (x : Rat) :
    Thin.Jet x (fun y => total xs (edge y id)) 0 (total xs (variation x)) := by
  induction xs with
  | nil => exact ⟨1,0,by grind,by simp only [nil];intros;grind⟩
  | cons e es ih =>
    have b := (edgeJet x e (h e (by simp)).2.1).add (ih (fun i l => h _ (by simp [l])))
    rw [show (0:Rat)+0=0 by grind] at b;exact b

theorem Columns.special (w : Columns k δ t xs ys) :
    t.l=0 ∧ t.r=1 ∧ t.u=0 ∧ t.v=0 ∧ t.top=t.bottom+1+δ := by
  have spec (x : Rat) (u : 0≤x) (v : x<1) :
      Thin.sign x (t.project δ)= -1 := by
    have m := ((spanJet xs w.horiz x).add (spanJet ys (relax w.tilted) x)).add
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
theorem Columns.parts (w : Columns k δ t xs ys) (a : 0≤x) (b : x<1) (f : Rat → Rat) :
    total xs (edge x f)+total ys (edge x (down δ x f)) =
      f t.bottom-f 0+(down δ x f (k+δ)-down δ x f t.top) := by
  have e := w.columns x f
  obtain ⟨l,r,u,v,_⟩ := w.special
  unfold Thin.Tile.lower Thin.Tile.upper outer at e
  rw [l,r,u,v,if_pos ⟨a,b⟩,if_pos ⟨a,b⟩,if_pos ⟨a,b⟩,show max (0-x) 0=0 by grind,
    show max (x-0) 0=x by grind,show t.bottom+2*δ*0=t.bottom by grind] at e
  unfold down at *;grind
theorem Columns.singleton (w : Columns k δ t xs ys) (a : 0≤x) (b : x<1) (c : Rat) :
    total xs (edge x (spike c)) = spike c t.bottom-spike c 0 := by
  obtain ⟨y,h,l,⟨j,m⟩,n,g⟩ := (((fixed xs x (spike c)).pair (varies w.wide ys x c)).pair
    ((avoid w.wide x c (k+δ)).pair (avoid w.wide x c t.top))).get a b
  have s := w.parts h l (spike c)
  rw [j,m,n,g] at s;grind

theorem Columns.rows (w : Columns k δ t xs ys) (a : 0≤x) (b : x<1) (f : Rat → Rat) :
    total xs (edge x f)=f t.bottom-f 0 ∧ total ys (edge x f)=f (k+δ)-f t.top := by
  have flat := endpointSum xs a b 0 t.bottom (w.singleton a b)
  refine ⟨flat f,?_⟩
  let g := fun z => f (z+2*δ*x)
  have v := w.parts a b g
  have e : down δ x g=f := by funext z;unfold down g;rw [show z-2*δ*x+2*δ*x=z by grind]
  rw [flat,e] at v;grind
variable {u v : Rat}
theorem spanZero (h : spans xs) (x : Rat) (l : ¬(0≤x ∧ x<1)) (f : Rat → Rat) :
    total xs (edge x f)=0 := by
  apply sumZero;intro e he;have := h _ he;unfold edge;grind

theorem integrateSpans (h : spans xs) (f : fills xs u v) (g w : Rat → Rat) :
    total xs (weight g w)=(g 1-g 0)*(w v-w u) := by
  let L := fun j => total xs (weight j w)-(j 1-j 0)*(w v-w u)
  have lin (a b : Rat → Rat) (k : Rat) :
      L (fun x => a x-k*b x)=L a-k*L b := by
    have r := addL xs w a b k
    unfold mass at r;unfold L;grind
  have bd (a : Rat → Rat) (j : ∀ x∈coords xs, a x=0) : L a=0 := by
    have r := (support xs a w j).1
    have a0 := j 0 (by simp [coords]);have a1 := j 1 (by simp [coords])
    unfold mass at r;unfold L;rw [a0,a1] at r ⊢;grind
  have cut (x : Rat) : L (step x)=0 := by
    have z : total xs (weight (step x) w)=0-total xs (edge x w) := by
      have l : total xs (fun _ => 0)=0 := sumZero _ _ (fun _ _ => rfl)
      rw [←l,←minus];apply sumEq;intro e he
      have := h _ he;unfold weight step edge;grind
    unfold L;rw [z]
    by_cases b : 0≤x ∧ x<1
    · rw [f x b.1 b.2];unfold step;grind
    · rw [spanZero h _ b];unfold step;grind
  have r := arbitrary _ _ lin bd cut g;unfold L at r;grind


#print axioms Columns.rows
#print axioms integrateSpans
end Rect.Slope
