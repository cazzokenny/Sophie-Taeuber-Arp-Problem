import SearchCompleteness

/- 1. Coordinates -/
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
namespace System75
set_option maxHeartbeats 3200000
variable {s t : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {r a b i : Nat} {vs zs xs : List V} {M : V → Word}
variable {D0 : V → Box → D} {e y : Pick} {d : D}
variable (G : Geometry s k ps c f r ys vs M D0)

abbrev Positions := List (Row × V)
abbrev Sample := Pick × V

def Ndir (x : V) (n : Int) : Int :=
  if n=0 then x.y else if n=1 then -x.x else if n=2 then -x.z
  else if n=3 then -x.y else if n=4 then x.x else x.z

def samples (P : Positions) : List Sample := P.flatMap (fun j => j.1.map (fun a => (a,j.2)))

def records (i : Nat) (n : Int) (x : Sample) : Bool :=
  decide ((x.1.a=i ∧ x.1.d=n) ∨ (x.1.b=i ∧ (x.1.d+3)%6=n))

def bound (s : Int) (P : Positions) (i : Nat) (n : Int) : Int :=
  match (samples P).find? (records i n) with
  | some x => Ndir x.2 n
  | none => s

def source (r i : Nat) (x : Sample) := x.1.a==i && rimSide r x.1

def disp (r : Nat) (P : Positions) (i : Nat) : Int :=
  match (samples P).find? (source r i) with
  | some x => Ndir x.2 x.1.d
  | none => 0

def lambda (s : Int) (r : Nat) (P : Positions) (i : Nat) : Int :=
  disp r P i-disp r P ((i+r-1)%r)+(3-used Search74.turn (P.map Prod.fst) i)*s

def along (x y : Sample) : Bool :=
  let n := x.1.d
  let h := (n+5)%6
  !reversePair x.1 y.1 || decide
    (y.1.d=(n+3)%6 ∧ Ndir x.2 n=Ndir y.2 n ∧ 1≤Ndir y.2 h-Ndir x.2 h)

/-- Direct evaluation before row reduction. Offset variables are integer
lattice coordinates in the same reference frame as the direction table. -/
def test (s : Int) (r : Nat) (P : Positions) : Bool :=
  P.all (fun x => axes.all (fun n => decide (-s<Ndir x.2 n ∧ Ndir x.2 n<s))) &&
  (samples P).all (fun x => (samples P).all (along x)) &&
  (List.range r).all (fun i => decide (0≤lambda s r P i))

def rotate (t : Int) (v : V) :=
  if t=0 then v else if t=1 then spin v else if t=2 then spin (spin v)
  else if t=3 then spin (spin (spin v)) else if t=4 then spin (spin (spin (spin v)))
  else spin (spin (spin (spin (spin v))))

theorem norm (u : 0≤t) (b : t<6) (v : V) (d : D) :
    Ndir (rotate t v) (shift t d)=normal v d := by
  have h : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> cases d <;>
    simp [Ndir,rotate,shift,code,normal,spin,V.z] <;> omega

theorem shiftPrev (d : D) (t : Int) : (shift t d+5)%6=shift t (prev d) :=
  (shifted t (by cases d <;> decide)).symm

noncomputable def register (ys : List Box) (M : V → Word) (D0 : V → Box → D)
    (t : Int) (v : V) := (block ys M D0 t v,rotate t (rv v))
noncomputable def project (ys : List Box) (M : V → Word) (D0 : V → Box → D)
    (t : Int) (xs : List V) := xs.map (register ys M D0 t)

theorem tables (ys : List Box) (M : V → Word) (D0 : V → Box → D) (t : Int) (xs : List V) :
    (project ys M D0 t xs).map Prod.fst=xs.map (block ys M D0 t) := by
  simp only [project,List.map_map];rfl

theorem unpack {x : Sample} (u : x∈samples (project ys M D0 t xs)) :
    ∃v∈xs, x.1∈block ys M D0 t v ∧ x.2=rotate t (rv v) := by
  obtain ⟨a,l,k⟩ := List.mem_flatMap.mp u
  obtain ⟨v,j,rfl⟩ := List.mem_map.mp l
  obtain ⟨b,i,rfl⟩ := List.mem_map.mp k
  exact ⟨v,j,i,rfl⟩

include G in
theorem recordArrow (t : Int) (l : v∈xs) (m : p∈ps) (_n : q∈ps) (k : arrow ys M v p q) :
    (⟨pos ys p,pos ys q,gap p v,shift t (D0 v p)⟩,rotate t (rv v))∈
    samples (project ys M D0 t xs) := by
  apply List.mem_flatMap.mpr
  refine ⟨_,List.mem_map.mpr ⟨v,l,rfl⟩,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
  apply List.mem_map.mpr
  refine ⟨_,(edgeIff _).mpr k,?_⟩
  simp only [datum,readPos (G.chart.tiles.subset m)]

end System75

/- 2. Offsets -/
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
namespace System75
set_option maxHeartbeats 3200000
variable {s t : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {r a b i : Nat} {vs zs xs : List V} {M : V → Word}
variable {D0 : V → Box → D} {e y : Pick} {d : D}
variable (G : Geometry s k ps c f r ys vs M D0)
variable {x y0 : Sample}

include G in
theorem present (a : xs.Perm vs) (z : written ps ys vs M D0 p d) (m : p∈ps) (t : Int) :
    ∃x∈samples (project ys M D0 t xs),records (pos ys p) (shift t d) x=true := by
  obtain ⟨v,j,q,n,y⟩ := z
  have b := a.mem_iff.mpr j
  rcases y with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact ⟨_,recordArrow G t b m n k,by simp [records]⟩
  exact ⟨_,recordArrow G t b n m k,by simp [records,shiftedOpp]⟩

include G in
theorem readBound (g : Dissection s k ps) (a : xs.Perm vs) (u : 0≤t) (h : t<6)
    (m : p∈ps) (d : D) :
    bound s (project ys M D0 t xs) (pos ys p) (shift t d)=limitsAt s ps ys vs M D0 p d := by
  unfold bound
  cases eq : (samples (project ys M D0 t xs)).find? (records (pos ys p) (shift t d)) with
  | none =>
    have k := List.find?_eq_none.mp eq
    have l : ¬written ps ys vs M D0 p d := by
      intro z
      obtain ⟨x,j,b⟩ := present G a z m t
      exact k _ j b
    simp [limitsAt,envelope,l]
  | some x =>
    have b := List.find?_some eq
    obtain ⟨v,i,j,k⟩ := unpack (List.mem_of_find?_eq_some eq)
    obtain ⟨p0,l,q,n,r0,e⟩ := decodePick G g (a.subset i) j
    have y := G.bounds _ (a.subset i) _ l _ n r0
    have w := G.chart.tiles.subset
    rw [records,decide_eq_true_eq,e] at b
    simp only [k,norm u h]
    rcases b with ⟨c0,r⟩|⟨c0,r⟩
    · obtain rfl := inj (w l) (w m) c0
      rw [←shiftInj r]
      exact y.1.symm
    obtain rfl := inj (w n) (w m) c0
    have w0 : (shift t (D0 v p0)+3)%6=shift t d := r
    rw [←shiftedOpp] at w0
    rw [←shiftInj w0]
    have flip (j : D) : normal (rv v) (rev j)= -normal (rv v) j := by
      cases j <;> simp [rev,normal]
    rw [flip]
    exact y.2.symm

include G in
theorem confirmSegment (g : Dissection s k ps) (a : xs.Perm vs) (u : 0≤t) (h : t<6)
    (l : x∈samples (project ys M D0 t xs)) (b : y0∈samples (project ys M D0 t xs)) :
    along x y0=true := by
  obtain ⟨v,i,j,k⟩ := unpack l
  obtain ⟨w,i',j',k'⟩ := unpack b
  obtain ⟨p,m,q,n,r0,e⟩ := decodePick G g (a.subset i) j
  simp only [along,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,decide_eq_true_eq,e,k,k']
  by_cases z : reversePair ⟨pos ys p,pos ys q,gap p v,shift t (D0 v p)⟩ y0.1=true
  · obtain ⟨y,f0⟩ := mate G g (a.subset i') m n j' z
    obtain ⟨v0,_,y1,y2⟩ := G.segments _ (a.subset i) _ (a.subset i') _ m _ n r0 y
    right
    rw [f0,v0,shiftedOpp,shiftPrev,norm u h,norm u h,norm u h,norm u h]
    exact ⟨rfl,y1,y2⟩
  exact .inl z

end System75

/- 3. ArcRead -/
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
namespace System75
set_option maxHeartbeats 3200000
variable {s t : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {r a b i : Nat} {vs zs xs : List V} {M : V → Word}
variable {D0 : V → Box → D} {e y : Pick} {d : D}
variable (G : Geometry s k ps c f r ys vs M D0)

include G in
theorem readDisp (g : Dissection s k ps) (a : xs.Perm vs) (u : 0≤t) (h : t<6)
    (m : p∈ps) (n : q∈ps) (j : v∈vs) (i : outsideArc r ys p q) (z : arrow ys M v p q) :
    disp r (project ys M D0 t xs) (pos ys p)=normal (rv v) (D0 v p) := by
  unfold disp
  cases eq : (samples (project ys M D0 t xs)).find? (source r (pos ys p)) with
  | none =>
    have b := List.find?_eq_none.mp eq _ (recordArrow G t (a.mem_iff.mpr j) m n z)
    exact (b (by simp [source,rimSide,i.1,i.2])).elim
  | some x =>
    have b := List.find?_some eq
    obtain ⟨w,l,y,k0⟩ := unpack (List.mem_of_find?_eq_some eq)
    obtain ⟨p0,l0,q0,l1,x0,e⟩ := decodePick G g (a.subset l) y
    simp only [source,Bool.and_eq_true,beq_iff_eq,e,rimSide,decide_eq_true_eq] at b
    have sub := G.chart.tiles.subset
    obtain rfl := inj (sub l0) (sub m) b.1
    obtain rfl := inj (sub l1) (sub n) (b.2.2.trans i.2.symm)
    have j0 := G.chart.sites.mem_iff.mpr j
    have j1 := G.chart.sites.mem_iff.mpr (a.subset l)
    have z0 := (G.chart.side _ j0 _ m _ n).mp z
    have z1 := (G.chart.side _ j1 _ m _ n).mp x0
    obtain ⟨_,_,_,_,_,o,_⟩ := G.raw.polygons _ m _ n (Face70.endsOf z0).2.2
    have eq1 := Option.some.inj ((o (some w) ⟨j1,z1⟩).trans (o (some v) ⟨j0,z0⟩).symm)
    subst w
    simp only [e,k0,norm u h]

theorem previous (r j : Nat) (a : j<r) : ((j+1)%r+r-1)%r=j := by
  by_cases h : j+1=r
  · rw [h,Nat.mod_self,Nat.zero_add,show r-1=j by omega,Nat.mod_eq_of_lt a]
  rw [Nat.mod_eq_of_lt (show j+1<r by omega),show j+1+r-1=j+r by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt a]

include G in
theorem arcValue (g : Dissection s k ps) (a : xs.Perm vs) (u : 0≤t) (h : t<6)
    (m : p∈ps) (y : pos ys p<r) :
    lambda s r (project ys M D0 t xs) (pos ys p)=arclength s p := by
  have e0 := (headOuter g G.raw G.chart m).mp y
  obtain ⟨q,n,y0⟩ := G.raw.input.ring.leave _ m e0
  obtain ⟨b,l,y1⟩ := G.raw.input.ring.arrive _ m e0
  have e := (G.chart.onRim _ n _ m).mp y0
  have f0 := (G.chart.onRim _ m _ l).mp y1
  obtain ⟨v,j,z⟩ := G.spokes _ n _ m e
  obtain ⟨w,i,b0⟩ := G.spokes _ m _ l f0
  have c0 := (G.arcs _ m _ n _ l e f0 _ j _ i z b0).2
  have prev : (pos ys p+r-1)%r=pos ys q := by rw [e.2,previous _ _ e.1]
  have turns := (paid G t a.subset m).1
  rw [sumPerm (a.trans G.chart.sites.symm)] at turns
  rw [lambda,tables,turns,prev,readDisp G g a u h n m j e z,readDisp G g a u h m l i f0 b0]
  unfold total at c0
  omega

include G in
theorem verified (g : Dissection s k ps) (a : xs.Perm vs) (u : 0≤t) (h : t<6) :
    test s r (project ys M D0 t xs)=true := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range]
  refine ⟨⟨?_,fun _ j _ l => confirmSegment G g a u h j l⟩,?_⟩
  · intro e j b z
    obtain ⟨v,i,rfl⟩ := List.mem_map.mp j
    obtain ⟨d,rfl⟩ := coversAxes t z
    simp only [register,norm u h]
    exact G.box _ (a.subset i) _
  intro i l
  obtain ⟨m,q⟩ := needed g (Nat.lt_of_lt_of_le l G.chart.count.2.2) G.chart
  have e := arcValue G g a u h m (by rw [q];exact l)
  rw [q] at e
  rw [e]
  exact arcNonneg (g.valid _ m) s
end System75

/- 4. Framed -/
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
namespace System75
set_option maxHeartbeats 3200000
variable {s t : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {r a b i : Nat} {vs zs xs : List V} {M : V → Word}
variable {D0 : V → Box → D} {e y : Pick} {d : D}
variable (G : Geometry s k ps c f r ys vs M D0)
open Mixed

def forward (x : Six Rat) : Six Rat := ⟨x.f,x.a,x.b,x.c,x.d,x.e⟩

theorem forwardRows {x b : Six Rat} (t : 0<(k:Rat)) (g : ModelRows k x b) :
    ModelRows k (forward x) (forward b) := by
  have l : Mixed.sides (C (forward x)) := by
    have z := g.polygon
    simp only [Mixed.sides,C,forward] at z ⊢;grind
  have q : Mixed.below (forward x) (forward b) := by
    have z := g.lower
    simp only [Mixed.below,forward] at z ⊢;grind
  have v : Mixed.below (forward b) Screen.ones := by
    have z := g.upper
    simp only [Mixed.below,forward,Screen.ones] at z ⊢;grind
  have y : Mixed.area (forward x)=Mixed.area x := by
    simp only [Mixed.area,form,dot,C,forward];grind
  have e : (k:Rat)*Mixed.area (forward x)=6 := y.symm ▸ g.equalArea
  have z : 0<Mixed.area (forward x) := y.symm ▸ g.positive
  refine ⟨l,q,v,e,z,fun _ _ _ i a f d => Screen.rowSmall i l q a z f t e d,?_,?_⟩
  · rintro rfl i
    exact Screen.span l q v (by grind) i
  rintro rfl
  exact (Screen.sumBound l q (w:=1) (by grind) (.inl rfl)).1 rfl

theorem transport {B : Int → Int} {x : Six Rat} (kp : 0<(k:Rat))
    (u : 0≤t) (h : t<6)
    (j : ModelRows k x (unitSix (1/s) (fun d => B (shift t d)))) :
    ∃q,ModelRows k q (unitSix (1/s) (fun d => B (code d))) := by
  have r1 := forwardRows kp j
  have r2 := forwardRows kp r1
  have r3 := forwardRows kp r2
  have r4 := forwardRows kp r3
  have r5 := forwardRows kp r4
  have h0 : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  rcases h0 with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,j⟩
  · exact ⟨_,r1⟩
  · exact ⟨_,r2⟩
  · exact ⟨_,r3⟩
  · exact ⟨_,r4⟩
  exact ⟨_,r5⟩

def Bvec (s : Int) (P : Positions) (i : Nat) :=
  unitSix (1/s) (fun d => bound s P i (code d))

include G in
theorem readRows (g : Dissection s k ps) (l : xs.Perm vs) (u : 0≤t) (h : t<6) (j : i<k) :
    ∃x,ModelRows k x (Bvec s (project ys M D0 t xs) i) := by
  obtain ⟨m,b⟩ := needed g j G.chart
  have y := G.rows _ m
  have e : (fun d => bound s (project ys M D0 t xs) i (shift t d))=
      limitsAt s ps ys vs M D0 (atId ys i) := by
    funext d
    have w := readBound G g l u h m d
    rw [b] at w;exact w
  rw [←e] at y
  exact transport (Rat.natCast_pos.mpr (by have := g.nontrivial;omega)) u h y

/-- Necessary feasibility expressed only in the coordinates of a generated
table. No reference to the physical tiles, graph or proof objects remains. -/
def Feasible (s : Int) (r k : Nat) (X : Table) :=
  ∃P : Positions,P.map Prod.fst=X ∧ test s r P=true ∧
    ∀i,i<k → ∃x,ModelRows k x (Bvec s P i)

theorem systems (t0 : Floor69.Range k) (g : Dissection s k ps) :
    ∃r,4≤r ∧ r≤k ∧ ∃ws∈candidates r k,∀pin : Arc,
      ∃X∈fast r k pin ws,Feasible s r k X := by
  obtain ⟨c,f,r,ys,vs,M,D0,b,l,h⟩ := exhaustive t0 g
  refine ⟨r,b.chart.count.2.1,b.chart.count.2.2,_,l,?_⟩
  intro pin
  obtain ⟨t,u,j,z⟩ := h pin
  rw [fastEq]
  have e := List.reverse_perm vs
  exact ⟨_,z vs (.refl _),_,tables _ _ _ _ _,verified b g e u j,fun _ x => readRows b g e u j x⟩

def Excluded (s : Int) (k : Nat) :=
  ∀r,4≤r → r≤k → ∀ws∈candidates r k,∃pin : Arc,∀X∈fast r k pin ws,¬Feasible s r k X

theorem obstruction (a : Floor69.Range k) (e : Excluded s k) :
    ¬∃ps,Dissection s k ps := by
  rintro ⟨ps,g⟩
  obtain ⟨r,i,l,w,m,t0⟩ := systems a g
  obtain ⟨pin,b⟩ := e _ i l _ m
  obtain ⟨X,u,h⟩ := t0 pin
  exact b _ u h
#print axioms systems
#print axioms obstruction
end System75
