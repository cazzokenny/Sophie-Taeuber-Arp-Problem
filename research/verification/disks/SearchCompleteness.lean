import Directions
import Patterns

/- 1. Blocks -/
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73
namespace Search74
set_option maxHeartbeats 3400000
variable {s t : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {r a b i : Nat} {vs zs xs : List V} {M : V → Word}
variable {D0 : V → Box → D} {e y : Pick} {d : D}
variable (G : Geometry s k ps c f r ys vs M D0)

def atId (ys : List Box) (a : Nat) := ys[a]?.getD (hex 0)
theorem readPos (m : p∈ys) : atId ys (pos ys p)=p := by
  rw [atId,lookup m];rfl

theorem needed (g : Dissection s k ps) (j : i<k) (o : Marking s k ps c f r ys vs M) :
    atId ys i∈ps ∧ pos ys (atId ys i)=i := by
  have l : i<ys.length := by rw [←o.tiles.length_eq,g.count];exact j
  have z : ys[i]?=some ys[i] := List.getElem?_eq_getElem l
  have n := number (o.tiles.nodup_iff.mp (inputGrid (Join20.equalOfPerfect g)).1.nodup) z
  rw [atId,z,Option.getD_some]
  exact ⟨o.tiles.mem_iff.mpr (List.getElem_mem l),n⟩

theorem headMap (x a : Nat) (l : Word) : (legs x a l).map Prod.fst=a::l := by
  induction l generalizing a <;> simp_all [legs]

theorem firsts (w : Word) : (edges w).map Prod.fst=w := by
  cases w
  · rfl
  exact headMap _ _ _

theorem appendLast (x a : Nat) (l : Word) :
    legs x a l=pairs (a::l)++[((a::l).getLast (by simp),x)] := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    rw [legs,ih,pairs,List.cons_append,List.getLast_cons_cons]

theorem edgeIff (w : Word) : (a,b)∈edges w ↔ around w a b := by
  cases w with
  | nil => simp [edges,around,pairs]
  | cons x l =>
    simp only [edges,appendLast,List.mem_append,List.mem_singleton,Prod.mk.injEq,around]
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x l),List.head?_cons,Option.some.injEq,Option.some.injEq]
    grind

theorem edgeLabels {l : Word} (m : (a,b)∈edges l) : a∈l ∧ b∈l := by
  rcases (edgeIff l).mp m with h|⟨x,y⟩
  · exact pairMembers h
  exact ⟨List.mem_of_getLast? x,List.mem_of_head? y⟩

def shift (t : Int) (d : D) := (code d+t)%6
noncomputable def datum (ys : List Box) (D0 : V → Box → D) (t : Int) (v : V) (z : Arc) : Pick :=
  ⟨z.1,z.2,gap (atId ys z.1) v,shift t (D0 v (atId ys z.1))⟩
noncomputable def block (ys : List Box) (M : V → Word) (D0 : V → Box → D) (t : Int) (v : V) : Row :=
  (edges (M v)).map (datum ys D0 t v)

include G in
theorem decodePoint (g : Dissection s k ps) (j : v∈vs) (l : a∈M v) :
    atId ys a∈ps ∧ pos ys (atId ys a)=a ∧ touch (atId ys a) v := by
  have x := G.chart.sites.mem_iff.mpr j
  obtain ⟨m,b⟩ := needed g ((G.chart.regular _ x).2.2.2 a l) G.chart
  exact ⟨m,b,(G.chart.occurs _ x _ m).mp (by rw [b];exact l)⟩

include G in
theorem decodeArrow (g : Dissection s k ps) (j : v∈vs) (l : (a,b)∈edges (M v)) :
    arrow ys M v (atId ys a) (atId ys b) := by
  have y := edgeLabels l
  unfold arrow
  rw [(decodePoint G g j y.1).2.1,(decodePoint G g j y.2).2.1,←edgeIff]
  exact l

include G in
theorem decodePick (g : Dissection s k ps) (j : v∈vs) (l : e∈block ys M D0 t v) :
    ∃p∈ps,∃q∈ps,arrow ys M v p q ∧ e=⟨pos ys p,pos ys q,gap p v,shift t (D0 v p)⟩ := by
  obtain ⟨⟨a,b⟩,h,rfl⟩ := List.mem_map.mp l
  obtain ⟨i,n,_⟩ := decodePoint G g j (edgeLabels h).1
  obtain ⟨m,o,_⟩ := decodePoint G g j (edgeLabels h).2
  exact ⟨_,i,_,m,decodeArrow G g j h,by rw [n,o];rfl⟩
end Search74

/- 2. Mass -/
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73
namespace Search74
set_option maxHeartbeats 3400000
variable {s t : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {r a b i : Nat} {vs zs xs : List V} {M : V → Word}
variable {D0 : V → Box → D} {e y : Pick} {d : D}
variable (G : Geometry s k ps c f r ys vs M D0)

theorem mapSum {α β : Type} (l : List α) (g : α → β) (F : β → Int) :
    tot (l.map g) F=tot l (fun x => F (g x)) := by
  simp [tot,Function.comp_def]

theorem pointSum {l : Word} (n : l.Nodup) (i : Nat) (F : Nat → Int) :
    tot l (fun a => if a=i then F a else 0)=if i∈l then F i else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨t,u⟩ := List.nodup_cons.mp n
    rw [consTot,ih u]
    by_cases e : a=i
    · subst a;simp [t]
    simp [e,Ne.symm e]

theorem notPresent (z : ¬touch p v) : gap p v=0 := by
  unfold gap
  rw [←zeroTot dirs]
  exact changeTot fun d _ => no (fun e => z (atEnd d e))

include G in
theorem wordSix (g : Dissection s k ps) (j : v∈vs) :
    tot (M v) (fun i => gap (atId ys i) v)=6 := by
  let cost := fun i => gap (atId ys i) v
  let fn := fun p i => if i=pos ys p then cost i else 0
  have t := G.chart.sites.mem_iff.mpr j
  have y := G.chart.tiles.subset
  have one (p) (m : p∈ps) : tot (M v) (fn p)=gap p v := by
    unfold fn
    rw [pointSum (G.chart.regular _ t).1]
    by_cases e : pos ys p∈M v
    · simp [cost,e,readPos (y m)]
    rw [if_neg e,notPresent (fun z => e ((G.chart.occurs _ t _ m).mpr z))]
  have all (i) (l : i∈M v) : tot ps (fun p => fn p i)=cost i := by
    obtain ⟨m,b,_⟩ := decodePoint G g j l
    have h : i∈ps.map (pos ys) := List.mem_map.mpr ⟨_,m,b⟩
    have n := mapNodup y G.raw.input.placed.toDivision.nodup
    have u := pointSum n i (fun _ => cost i)
    rw [mapSum,if_pos h] at u
    simpa only [fn,eq_comm] using u
  have y0 := changeTot one
  rw [swapTot,changeTot all,G.sectors _ j] at y0
  exact y0

def score (F : Int → Int) (x : Pick) := F x.g
include G in
theorem chargeAt (t : Int) (j : v∈vs) (m : p∈ps) (F : Int → Int) :
    atTile (score F) (pos ys p) (block ys M D0 t v)=
      if pos ys p∈M v then F (gap p v) else 0 := by
  let cost := fun i => if i=pos ys p then F (gap (atId ys i) v) else 0
  have z : atTile (score F) (pos ys p) (block ys M D0 t v)=tot (M v) cost := by
    rw [show atTile (score F) (pos ys p) (block ys M D0 t v)=
        tot (block ys M D0 t v) (fun e => if e.a=pos ys p then score F e else 0) from rfl,
      block,mapSum]
    calc
      _ = tot ((edges (M v)).map Prod.fst) cost := (mapSum _ _ _).symm
      _ = _ := by rw [firsts]
  have i := G.chart.sites.mem_iff.mpr j
  rw [z]
  unfold cost
  rw [pointSum (G.chart.regular _ i).1 (pos ys p) (fun a => F (gap (atId ys a) v)),
    readPos (G.chart.tiles.subset m)]

include G in
theorem turnAt (t : Int) (j : v∈vs) (m : p∈ps) :
    atTile turn (pos ys p) (block ys M D0 t v)=bend p v ∧
    atTile sharp (pos ys p) (block ys M D0 t v)=tag (0<bend p v) := by
  have r1 := chargeAt G t j m (fun n => 3-n)
  have r2 := chargeAt G t j m (fun n => if 0<3-n then 1 else 0)
  have i := G.chart.sites.mem_iff.mpr j
  by_cases e : pos ys p∈M v
  · rw [if_pos e] at r1 r2
    have b : 3-gap p v=bend p v := by have := G.angle _ j _ m e;omega
    rw [b] at r1 r2
    refine ⟨r1,?_⟩
    by_cases h : 0<bend p v
    · rw [yes h];rw [if_pos h] at r2;exact r2
    rw [no h];rw [if_neg h] at r2;exact r2
  rw [if_neg e] at r1 r2
  have u := away (G.raw.input.placed.ok _ m) (fun z => e ((G.chart.occurs _ i _ m).mpr z))
  rw [u,no (by decide : ¬(0:Int)<0)]
  exact ⟨r1,r2⟩
end Search74

/- 3. Menus -/
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73
namespace Search74
set_option maxHeartbeats 3400000
variable {s t : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {r a b i : Nat} {vs zs xs : List V} {M : V → Word}
variable {D0 : V → Box → D} {e y : Pick} {d : D}
variable (G : Geometry s k ps c f r ys vs M D0)

theorem axisIff (z : Int) : z∈axes ↔ 0≤z ∧ z<6 := by simp [axes];omega
theorem moveIff (z : Int) : z∈choices ↔ 1≤z ∧ z≤3 := by simp [choices];omega
theorem shiftExists (d : D) (t : Int) : shift t d∈axes := by
  rw [axisIff,shift];omega
theorem shifted {x : Int} (t : Int) {i j : D} (y : code j=(code i+x)%6) :
    shift t j=(shift t i+x)%6 := by unfold shift;omega

include G in
theorem runLegs (g : Dissection s k ps) (j : v∈vs) (t : Int) (x a : Nat) (l : Word)
    (sub : legs x a l ⊆ edges (M v)) (u : Box) (m : u∈ps) (inc : arrow ys M v u (atId ys a)) :
    (legs x a l).map (datum ys D0 t v) ∈
      paths (legs x a l) (shift t (D0 v u)) (tot (a::l) (fun b => gap (atId ys b) v)) := by
  have startStep (u : Box) (m : u∈ps) (a b : Nat) (inc : arrow ys M v u (atId ys a))
      (l : (a,b)∈edges (M v)) :
      atId ys a∈ps ∧ gap (atId ys a) v∈choices ∧
        shift t (D0 v (atId ys a))=(shift t (D0 v u)+gap (atId ys a) v)%6 := by
    have h := edgeLabels l
    obtain ⟨n,w,_⟩ := decodePoint G g j h.1
    have q := G.angle _ j _ n (by rw [w];exact h.1)
    exact ⟨n,(moveIff _).mpr ⟨q.1,q.2.1⟩,shifted t
      (G.turn _ j _ m _ n _ (decodePoint G g j h.2).1 inc (decodeArrow G g j l))⟩
  induction l generalizing a u with
  | nil =>
    obtain ⟨_,e,r⟩ := startStep u m a x inc (sub List.mem_cons_self)
    rw [legs,List.map_cons,List.map_nil,paths,List.mem_flatMap]
    refine ⟨_,e,?_⟩
    simp only [consTot,nilTot,Int.add_zero,Int.le_refl,if_true,Int.sub_self,paths,List.map_cons,
      List.map_nil,List.mem_singleton,datum,r]
  | cons b l ih =>
    rw [legs,List.cons_subset] at sub
    obtain ⟨n,e,r⟩ := startStep u m a b inc sub.1
    have next := decodeArrow G g j sub.1
    have zero : 0≤tot (b::l) (fun i => gap (atId ys i) v) := by
      rw [←zeroTot (b::l)]
      apply minTot;intro i z
      rw [←headMap x b l] at z
      obtain ⟨⟨i',n⟩,w,rfl⟩ := List.mem_map.mp z
      have y := edgeLabels (sub.2 w)
      obtain ⟨p0,x0,_⟩ := decodePoint G g j y.1
      exact Int.le_trans (by decide : (0:Int)≤1)
        (G.angle _ j _ p0 (by rw [x0];exact y.1)).1
    rw [legs,List.map_cons,paths,List.mem_flatMap]
    refine ⟨_,e,?_⟩
    rw [consTot,if_pos (by omega),←r,show ∀a b : Int,a+b-a=b by intros;omega,List.mem_map]
    exact ⟨_,ih b sub.2 _ n next,rfl⟩

include G in
theorem menuComplete (g : Dissection s k ps) (j : v∈vs) (t : Int) :
    block ys M D0 t v ∈ menu (M v) := by
  have i := G.chart.sites.mem_iff.mpr j
  have size := (G.chart.regular _ i).2.1
  obtain ⟨a,l,w⟩ : ∃a l,M v=a::l := by
    cases z : M v with
    | nil => rw [z] at size;contradiction
    | cons => exact ⟨_,_,rfl⟩
  obtain ⟨n,_,z⟩ := decodePoint (a:=a) G g j (by rw [w];simp)
  obtain ⟨u,m,y⟩ := arrives G.raw.input.placed i n z
  have z0 := runLegs G g j t a a l (by rw [w,edges];exact List.Subset.refl _) u m
    ((G.chart.side _ i _ m _ n).mpr y)
  have b := wordSix G g j
  rw [w] at b
  rw [b] at z0
  rw [block,w,menu,List.mem_flatMap,edges]
  exact ⟨_,shiftExists _ _,z0⟩
end Search74

/- 4. Partial -/
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73
namespace Search74
set_option maxHeartbeats 3400000
variable {s t : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {r a b i : Nat} {vs zs xs : List V} {M : V → Word}
variable {D0 : V → Box → D} {e y : Pick} {d : D}
variable (G : Geometry s k ps c f r ys vs M D0)

theorem splitTotal {α : Type} (l m : List α) (F : α → Int) :
    tot (l++m) F=tot l F+tot m F := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.cons_append,consTot,consTot,ih];omega

include G in
theorem unpaid (sub : xs ⊆ vs) (m : p∈ps) :
    0≤tot xs (bend p) ∧ tot xs (bend p)≤2*inc (xs.map M) (pos ys p) ∧
    tot xs (fun v => tag (0<bend p v))≤inc (xs.map M) (pos ys p) := by
  have h := G.raw.input.placed
  have w := G.chart.sites.symm.subset
  have ct : inc (xs.map M) (pos ys p)=tot xs (fun v => tag (touch p v)) := by
    rw [incMap]
    apply changeTot;intro v i; rw [G.chart.occurs _ (w (sub i)) _ m]
  rw [ct]
  refine ⟨?_,?_,?_⟩
  · rw [←zeroTot xs]; exact minTot fun _ j => (turnBound h m (w (sub j))).1
  · rw [show ∀z : Int,2*z=z+z by intro;omega,←addTot]
    apply minTot;intro v i
    by_cases b : touch p v
    · rw [yes b];exact (turnBound h m (w (sub i))).2
    rw [no b,away (h.ok _ m) b];omega
  apply minTot;intro v _
  by_cases b : touch p v
  · rw [yes b];exact (boundsTag _).2
  rw [no b,away (h.ok _ m) b,no (by decide : ¬ (0:Int)<0)];decide

include G in
theorem paid (t : Int) (sub : zs⊆vs) (m : p∈ps) :
    used turn (zs.map (block ys M D0 t)) (pos ys p)=tot zs (bend p) ∧
    used sharp (zs.map (block ys M D0 t)) (pos ys p)=tot zs (fun v => tag (0<bend p v)) := by
  constructor
  · exact (mapSum zs (block ys M D0 t) (atTile turn (pos ys p))).trans
      (changeTot fun _ j => (turnAt G t (sub j) m).1)
  exact (mapSum zs (block ys M D0 t) (atTile sharp (pos ys p))).trans
    (changeTot fun _ j => (turnAt G t (sub j) m).2)

include G in
theorem safePrune (g : Dissection s k ps) (t : Int) (h : (xs++zs).Perm vs) :
    viable r k (xs.map M) (zs.map (block ys M D0 t))=true := by
  have l : xs⊆vs := fun _ i => h.subset (List.mem_append_left _ i)
  have y : zs⊆vs := fun _ i => h.subset (List.mem_append_right _ i)
  have sum (F : V → Int) : tot c.nodes F=tot xs F+tot zs F := by
    rw [sumPerm (G.chart.sites.trans h.symm),splitTotal]
  rw [viable,List.all_eq_true]
  intro i n
  obtain ⟨m,b⟩ := needed g (List.mem_range.mp n) G.chart
  have due := unpaid G l m
  have known := paid G t y m
  rw [b,incCount] at due
  rw [b] at known
  dsimp only
  split
  next k =>
    have e := G.outer _ m (by rw [b];exact k)
    rw [total,sum] at e
    rw [decide_eq_true_eq]
    omega
  next k =>
    obtain ⟨a0,a1⟩ := G.inner _ m (by omega)
    rw [total,sum] at a0
    rw [Turn73.corners,sum] at a1
    rw [decide_eq_true_eq]
    omega

theorem pass (v : V) (xs zs : List V) :
    (xs++v::zs).Perm (v::xs++zs) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (ih.cons x).trans (.swap _ _ _)

end Search74

/- 5. Compass -/
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73
namespace Search74
set_option maxHeartbeats 3400000
variable {s t : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {r a b i : Nat} {vs zs xs : List V} {M : V → Word}
variable {D0 : V → Box → D} {e y : Pick} {d : D}
variable (G : Geometry s k ps c f r ys vs M D0)

theorem shiftedOpp (t : Int) (d : D) : shift t (rev d)=(shift t d+3)%6 := by
  exact shifted t (codeOpposite d)
theorem shiftedTwo (t : Int) (d : D) : shift t (nxt (nxt d))=(shift t d+2)%6 :=
  shifted t (by cases d <;> decide)
theorem shiftedFour (t : Int) (d : D) : shift t (rev (nxt d))=(shift t d+4)%6 :=
  shifted t (by cases d <;> decide)

theorem shiftInj {i : D} (h : shift t d=shift t i) : d=i := by
  have x := codeRange d;have y := codeRange i
  have u : code d=code i := by unfold shift at h;omega
  cases i <;> cases d <;> simp [code] at u ⊢

theorem coversAxes {x : Int} (t : Int) (h : x∈axes) : ∃d,x=shift t d := by
  have e := (axisIff _).mp h
  have l : (x-t)%6∈axes := (axisIff _).mpr (by omega)
  have choice : ∃d,code d=(x-t)%6 := by
    simp only [axes,List.mem_cons,List.mem_nil_iff,or_false] at l
    rcases l with u|u|u|u|u|u
    · exact ⟨E,u.symm⟩
    · exact ⟨N,u.symm⟩
    · exact ⟨L,u.symm⟩
    · exact ⟨W,u.symm⟩
    · exact ⟨S,u.symm⟩
    exact ⟨R,u.symm⟩
  obtain ⟨d,w⟩ := choice
  exact ⟨d,by unfold shift;omega⟩

include G in
theorem mate (g : Dissection s k ps) (j : w∈vs) (m : p∈ps) (n : q∈ps)
    (z : y∈block ys M D0 t w) (b : reversePair ⟨pos ys p,pos ys q,gap p v,shift t (D0 v p)⟩ y=true) :
    arrow ys M w q p ∧ y.d=shift t (D0 w q) := by
  obtain ⟨a,i,u,l,f,rfl⟩ := decodePick G g j z
  rw [reversePair,decide_eq_true_eq] at b
  have k := G.chart.tiles.subset
  obtain rfl := inj (k m) (k l) b.1
  obtain rfl := inj (k n) (k i) b.2
  exact ⟨f,rfl⟩

include G in
theorem reciprocal (g : Dissection s k ps) (t : Int) (sub : zs⊆vs) (i : v∈vs) :
    consistent (zs.map (block ys M D0 t)) (block ys M D0 t v)=true := by
  simp only [consistent,List.all_eq_true]
  intro e j z h y k
  obtain ⟨p,m,q,n,u,rfl⟩ := decodePick G g i j
  obtain ⟨w,l,rfl⟩ := List.mem_map.mp h
  rw [Bool.or_eq_true]
  by_cases b : reversePair ⟨pos ys p,pos ys q,gap p v,shift t (D0 v p)⟩ y=true
  · obtain ⟨x,r⟩ := mate G g (sub l) m n k b
    exact .inr (beq_iff_eq.mpr (by rw [r,(G.segments _ i _ (sub l) _ m _ n u x).1,shiftedOpp]))
  exact .inl (by rw [Bool.not_eq_true'];grind)

include G in
theorem origin (g : Dissection s k ps) (pin : Arc) :
    ∃t,∀v∈vs,pinned pin (block ys M D0 t v)=true := by
  by_cases y : ∃v∈vs,∃p∈ps,∃q∈ps,arrow ys M v p q ∧ (pos ys p,pos ys q)=pin
  · obtain ⟨v,j,p,m,q,n,z,rfl⟩ := y
    refine ⟨-code (D0 v p),?_⟩
    intro w i
    simp only [pinned,List.all_eq_true,decide_eq_true_eq,Prod.mk.injEq]
    intro e h k
    obtain ⟨a,l,b,u,t0,rfl⟩ := decodePick G g i h
    have s0 := G.chart.tiles.subset
    obtain rfl := inj (s0 l) (s0 m) k.1
    obtain rfl := inj (s0 u) (s0 n) k.2
    obtain ⟨ne,x⟩ := (flipSign _ _ _ _).mp (G.labels _ j _ m _ n z)
    have b0 := ((flipSign _ _ _ _).mp (G.labels _ i _ m _ n t0)).2
    have eq := congrArg rd (uniqueLine G.raw.input.placed.toDivision m n ne x b0).1
    rw [dd,dd] at eq
    simp only [shift,eq];omega
  refine ⟨0,?_⟩
  intro v i
  simp only [pinned,List.all_eq_true,decide_eq_true_eq]
  intro e h k
  obtain ⟨a,l,b,u,t0,rfl⟩ := decodePick G g i h
  exact (y ⟨_,i,_,l,_,u,t0,k⟩).elim

end Search74

/- 6. PathsOK -/
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73
namespace Search74
set_option maxHeartbeats 3400000
variable {s t : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {r a b i : Nat} {vs zs xs : List V} {M : V → Word}
variable {D0 : V → Box → D} {e y : Pick} {d : D}
variable (G : Geometry s k ps c f r ys vs M D0)

include G in
theorem toTrace (g : Dissection s k ps) (sub : zs⊆vs) (n : Nat) (j : v∈vs)
    (b : reaches r (zs.map (block ys M D0 t)) (shift t d) n (block ys M D0 t v)=true) :
    Trace ps ys vs M r D0 d v := by
  induction n generalizing v with
  | zero =>
    simp only [reaches,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at b
    obtain ⟨e,u,eq,x⟩ := b
    obtain ⟨p,m,q,l,y,rfl⟩ := decodePick G g j u
    rw [rimSide,decide_eq_true_eq] at x
    exact .rim j m l y (shiftInj eq) x.1 x.2
  | succ n ih =>
    rw [reaches,List.any_eq_true] at b
    obtain ⟨e,u,z⟩ := b
    rw [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at z
    obtain ⟨eq,x⟩ := z
    obtain ⟨p,m,q,l,y,rfl⟩ := decodePick G g j u
    rcases x with k|k
    · rw [rimSide,decide_eq_true_eq] at k
      exact .rim j m l y (shiftInj eq) k.1 k.2
    obtain ⟨row,h,t0⟩ := List.any_eq_true.mp k
    obtain ⟨w,l0,rfl⟩ := List.mem_map.mp h
    obtain ⟨rev,hb⟩ := Bool.and_eq_true _ _ |>.mp t0
    obtain ⟨f,i,s0⟩ := List.any_eq_true.mp rev
    have r0 := (mate G g (sub l0) m l i s0).1
    exact .via j m l y (shiftInj eq) (sub l0) r0 (ih (sub l0) hb)

include G in
theorem safeRay (g : Dissection s k ps) (t : Int) (sub : zs⊆vs) (n : Nat) (j : v∈vs) :
    permitted r (zs.map (block ys M D0 t)) n (block ys M D0 t v)=true := by
  rw [permitted,List.all_eq_true]
  intro x i
  obtain ⟨d,rfl⟩ := coversAxes t i
  rw [Bool.not_eq_true',Bool.eq_false_iff,Ne,Bool.and_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    ←shiftedOpp,←shiftedTwo,←shiftedFour]
  rintro ⟨y,z⟩
  have h := G.forbidden _ j _ (toTrace G g sub n j y)
  rcases z with u|⟨u,w⟩
  · exact h.1 (toTrace G g sub n j u)
  exact h.2 ⟨toTrace G g sub n j u,toTrace G g sub n j w⟩

include G in
theorem filtered (g : Dissection s k ps) (pin : Arc) (j : v∈vs)
    (x : pinned pin (block ys M D0 t v)=true) :
    block ys M D0 t v∈prepare r pin (M v) := by
  exact List.mem_filter.mpr ⟨menuComplete G g j t,
    (Bool.and_eq_true _ _).mpr ⟨x,safeRay G g t (List.nil_subset _) 0 j⟩⟩

end Search74

/- 7. AllTables -/
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73
namespace Search74
set_option maxHeartbeats 3400000
variable {s t : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {r a b i : Nat} {vs zs xs : List V} {M : V → Word}
variable {D0 : V → Box → D} {e y : Pick} {d : D}
variable (G : Geometry s k ps c f r ys vs M D0)

include G in
theorem sweepComplete (g : Dissection s k ps) (pin : Arc)
    (h : ∀v∈vs,pinned pin (block ys M D0 t v)=true) (l : (xs++zs).Perm vs) :
    (xs.reverse++zs).map (block ys M D0 t) ∈
      sweep r k pin (xs.map M) (zs.map (block ys M D0 t)) := by
  induction xs generalizing zs with
  | nil =>
    have z : zs⊆vs := l.subset
    have a : allowed r (zs.map (block ys M D0 t))=true := by
      rw [allowed,List.all_eq_true]
      intro u j
      obtain ⟨v,i,rfl⟩ := List.mem_map.mp j
      exact safeRay G g t z _ (z i)
    simp [sweep,a]
  | cons v xs ih =>
    have b : v∈vs := l.subset List.mem_cons_self
    have z : zs⊆vs := fun _ i => l.subset (List.mem_append_right _ i)
    have l' := (pass v xs zs).trans l
    have u := reciprocal G g t z b
    have w := safePrune G g t l'
    rw [List.map_cons] at w
    rw [List.map_cons,sweep,List.mem_flatMap]
    refine ⟨_,filtered G g pin b (h _ b),?_⟩
    rw [if_pos ((Bool.and_eq_true _ _).mpr ⟨u,w⟩)]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.map_cons] using ih l'

include G in
theorem anyOrder (g : Dissection s k ps) (pin : Arc) :
    ∃t,0≤t ∧ t<6 ∧ ∀xs : List V,xs.Perm vs →
      xs.reverse.map (block ys M D0 t)∈enumerate r k pin (xs.map M) := by
  obtain ⟨t,h⟩ := origin G g pin
  have eq : block ys M D0 (t%6)=block ys M D0 t := by
    funext v
    have e : shift (t%6)=shift t := by funext d;unfold shift;omega
    unfold block
    apply List.map_congr_left;intro z _
    simp only [datum,e]
  refine ⟨t%6,by omega,by omega,?_⟩
  intro xs z
  rw [eq]
  have y : (xs++[]).Perm vs := by simpa using z
  simpa only [List.append_nil,List.map_nil,enumerate] using sweepComplete G g pin h y

/-- The expression on the right is computed entirely from a list of
numbered polygons. The table on the left uses the directions, labels and
angular gaps of one and the same physical dissection. -/
def Indexed (s : Int) (k : Nat) (ps : List Box) :=
  ∃c f r ys vs M D0,Geometry s k ps c f r ys vs M D0 ∧
    vs.map M∈candidates r k ∧ ∀pin : Arc,∃t,0≤t ∧ t<6 ∧ ∀xs : List V,xs.Perm vs →
      xs.reverse.map (block ys M D0 t)∈enumerate r k pin (xs.map M)

theorem exhaustive (a : Floor69.Range k) (g : Dissection s k ps) : Indexed s k ps := by
  obtain ⟨_,_,_,_,_,_,_,h,l⟩ := realize a g
  exact ⟨_,_,_,_,_,_,_,h,l,anyOrder h g⟩
theorem seven (g : Dissection s 7 ps) : Indexed s 7 ps :=
  exhaustive (by unfold Floor69.Range;decide) g
theorem eight (g : Dissection s 8 ps) : Indexed s 8 ps :=
  exhaustive (by unfold Floor69.Range;decide) g
theorem nine (g : Dissection s 9 ps) : Indexed s 9 ps :=
  exhaustive (by unfold Floor69.Range;decide) g

#print axioms seven
#print axioms eight
#print axioms nine
end Search74
