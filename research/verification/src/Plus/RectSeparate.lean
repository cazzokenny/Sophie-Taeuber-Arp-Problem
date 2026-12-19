import Plus.RectSlope
open Contact Poly Peel
namespace Rect.Slope
set_option maxHeartbeats 990000
variable {k : Nat} {δ x : Rat} {t : Tile} {xs ys : List Box}
def right (x : Rat) (P : Rat → Prop) :=
  ∃ r, x<r ∧ ∀ y, x<y → y<r → P y
theorem right.pair {P Q : Rat → Prop} (h : right x P) (g : right x Q) :
    right x (fun y => P y ∧ Q y) := by
  obtain ⟨a,b,c⟩ := h;obtain ⟨d,e,f⟩ := g
  exact ⟨min a d,by grind,fun y l r => ⟨c y l (by grind),f y l (by grind)⟩⟩
theorem right.get {P : Rat → Prop} (h : right x P) (a : 0≤x) (b : x<1) :
    ∃ y, 0≤y ∧ y<1 ∧ P y := by
  obtain ⟨r,c,g⟩ := h
  let y := (x+min r 1)/2
  have w : y*2=x+min r 1 := Rat.div_mul_cancel (by decide)
  exact ⟨y,by grind,by grind,g _ (by grind) (by grind)⟩

theorem steady (x u : Rat) : right x (fun y => (u≤y ↔ u≤x)) := by
  refine ⟨if x<u then u else x+1,by grind,by intro y h j;grind⟩
theorem fixed (xs : List Box) (x : Rat) (f : Rat → Rat) :
    right x (fun y => total xs (edge y f)=total xs (edge x f)) := by
  induction xs with
  | nil => exact ⟨x+1,by grind,fun _ _ _ => rfl⟩
  | cons e es ih =>
    obtain ⟨z,h,a⟩ := ((steady x e.l).pair (steady x e.r)).pair ih
    refine ⟨z,h,?_⟩
    intro y l u
    obtain ⟨⟨left,r⟩,k⟩ := a y l u
    rw [cons,cons,k];unfold edge;grind
theorem avoid (d : 0<δ) (x c z : Rat) :
    right x (fun y => down δ y (spike c) z=0) := by
  let u := (z-c)/(2*δ)
  have b : 0<2*δ := by grind
  have h : u*(2*δ)=z-c := Rat.div_mul_cancel (by grind)
  refine ⟨if x<u then u else x+1,by grind,?_⟩
  intro y l r
  have m : y≠u := by grind
  unfold down spike
  exact if_neg (fun e => m (canc b (by grind)))

theorem varies (d : 0<δ) (ys : List Box) (x c : Rat) :
    right x (fun y => total ys (edge y (down δ y (spike c)))=0) := by
  induction ys with
  | nil => exact ⟨x+1,by grind,fun _ _ _ => rfl⟩
  | cons e es ih =>
    obtain ⟨z,h,a⟩ := ((avoid d x c e.b).pair (avoid d x c e.t)).pair ih
    refine ⟨z,h,?_⟩
    intro y l u
    obtain ⟨⟨left,r⟩,k⟩ := a y l u
    rw [cons,k];unfold edge;rw [left,r];grind

theorem Sector.parts (w : Sector k δ t xs ys) (a : 0≤x) (b : x<1) (f : Rat → Rat) :
    total xs (edge x f)+total ys (edge x (down δ x f)) =
      f t.bottom-f 0+(down δ x f (k+δ)-down δ x f t.top) := by
  have e := w.columns x f
  obtain ⟨l,r,u,v,_⟩ := w.special
  unfold Thin.Tile.lower Thin.Tile.upper outer at e
  rw [l,r,u,v,if_pos ⟨a,b⟩,if_pos ⟨a,b⟩,if_pos ⟨a,b⟩,show max (0-x) 0=0 by grind,
    show max (x-0) 0=x by grind,show t.bottom+2*δ*0=t.bottom by grind] at e
  unfold down at *;grind
theorem Sector.singleton (w : Sector k δ t xs ys) (a : 0≤x) (b : x<1) (c : Rat) :
    total xs (edge x (spike c)) = spike c t.bottom-spike c 0 := by
  obtain ⟨y,h,l,⟨j,m⟩,n,g⟩ := (((fixed xs x (spike c)).pair (varies w.wide ys x c)).pair
    ((avoid w.wide x c (k+δ)).pair (avoid w.wide x c t.top))).get a b
  have s := w.parts h l (spike c)
  rw [j,m,n,g] at s;grind

theorem deltaSum (xs : List Box) (x : Rat) (f : Rat → Rat) :
    total xs (edge x f)=total xs (fun e => f e.t*(if e.l≤x ∧ x<e.r then 1 else 0))-
      total xs (fun e => f e.b*(if e.l≤x ∧ x<e.r then 1 else 0)) := by
  rw [←minus];apply sumEq;intro e _;unfold edge;split <;> grind

theorem endpointSum (xs : List Box) {x : Rat} (h : 0≤x) (r : x<1) (u v : Rat)
    (w : ∀ c, total xs (edge x (spike c))=spike c v-spike c u)
    (f : Rat → Rat) : total xs (edge x f)=f v-f u := by
  let z : Box := ⟨0,1,v,u⟩
  let wt := fun e : Box => if e.l≤x ∧ x<e.r then (1:Rat) else 0
  have val (c : Rat) (a : Box → Rat) :
      total xs (fun e => stamp c (a e) (wt e))=total xs (fun e => spike c (a e)*wt e) := by
    apply sumEq;intro e _;unfold stamp spike;grind
  have wz : wt z=1 := if_pos ⟨h,r⟩
  have b := byLabels (z::xs) Box.t Box.b wt wt (by
    intro c
    rw [cons,cons,wz,val,val]
    have p := w c
    rw [deltaSum] at p
    change stamp c u 1+_=stamp c v 1+_
    rw [show stamp c u 1=spike c u by unfold stamp spike;grind,
        show stamp c v 1=spike c v by unfold stamp spike;grind]
    unfold wt;grind) f
  rw [cons,cons,wz] at b
  change f u*1+_=f v*1+_ at b
  rw [deltaSum];unfold wt at b;grind

theorem Sector.rows (w : Sector k δ t xs ys) (a : 0≤x) (b : x<1) (f : Rat → Rat) :
    total xs (edge x f)=f t.bottom-f 0 ∧ total ys (edge x f)=f (k+δ)-f t.top := by
  have flat := endpointSum xs a b 0 t.bottom (w.singleton a b)
  refine ⟨flat f,?_⟩
  let g := fun z => f (z+2*δ*x)
  have v := w.parts a b g
  have e : down δ x g=f := by funext z;unfold down g;rw [show z-2*δ*x+2*δ*x=z by grind]
  rw [flat,e] at v;grind
#print axioms Sector.rows
end Rect.Slope
