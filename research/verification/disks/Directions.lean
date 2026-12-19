import Turning
import Plus.GridInitial

/- 1. Lines -/
open Poly hiding L R step
open HalfNet hiding start
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72
namespace Turn73
set_option maxHeartbeats 3500000
variable {s : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {i j d : D} {r : Nat} {vs : List V} {M : V → Word}



/-- Only the incidence information is needed after the generation step.
Keeping it separate lets the same geometric argument run in any cycle
notation and tile numbering that preserve the outer order. -/
structure Marking (s : Int) (k : Nat) (ps : List Box) (c : Graph) (_f : V → Box)
    (r : Nat) (ys : List Box) (vs : List V) (A : V → Word) : Prop where
  tiles : ps.Perm ys
  sites : c.nodes.Perm vs
  count : (r:Int)=c.r ∧ 4≤r ∧ r≤k
  order : Numbering s ps ys r k
  onRim : ∀p∈ps,∀q∈ps,Next s q p ↔ pos ys p<r ∧ pos ys q=(pos ys p+1)%r
  occurs : ∀v∈c.nodes,∀p∈ps,pos ys p∈A v ↔ touch p v
  side : ∀v∈c.nodes,∀p∈ps,∀q∈ps,Polygon72.around (A v) (pos ys p) (pos ys q) ↔ Follows v p q
  reflected : ∀v∈c.nodes,∀p∈ps,∀q∈ps,Polygon72.around (A v) (pos ys p) (pos ys q) ↔ ∃d,rightLeft v p q d
  regular : ∀v∈c.nodes,(A v).Nodup ∧ 3≤(A v).length ∧ (A v).length≤6 ∧ ∀i∈A v,i<k

def asMarking (o : Chart s k ps c f r ys vs M) : Marking s k ps c f r ys vs M :=
  ⟨o.tiles,o.sites,o.count,o.order,o.onRim,o.form.occurs,o.side,o.reflected,o.regular⟩

/-- Normal determinant [e_d,X] in the program coordinates. -/
def normal (v : V) : D → Int
  | E => v.y | N => -v.x | L => -v.z | W => -v.y | S => v.x | R => v.z

def code : D → Int
  | E => 0 | N => 1 | L => 2 | W => 3 | S => 4 | R => 5

theorem codeRange (d : D) : 0≤code d ∧ code d<6 := by cases d <;> decide
theorem codeOpposite (d : D) : code (rev d)=(code d+3)%6 := by cases d <;> decide
theorem reflectOpposite (d : D) : rd (rev d)=rev (rd d) := by cases d <;> rfl

theorem codeSpan {g : Int} (u : span (rd d) (rd i) g) : code d=(code i+g)%6 := by
  have t : ∀d i g,span d i g → code (rd d)=(code (rd i)+g)%6 := by
    intro j b n x
    rcases x with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases j <;> decide
  simpa only [dd] using t _ _ _ u

theorem line (a : Division (hex s) ps) (m : p∈ps) (n : q∈ps) (x : rightLeft v p q d) :
    H p (rd d)=normal (rv v) d ∧ H q (rev (rd d))= -normal (rv v) d := by
  obtain ⟨e,g⟩ := (flipSign _ _ _ _).mp x
  have y := separates a m n e g
  cases d <;> simp only [rd,H,rev,divider,normal,rv,V.z] at y ⊢ <;> omega

theorem maxCoord (x : Deep (hex s) v) (d : D) : -s<normal (rv v) d ∧ normal (rv v) d<s := by
  cases d <;> simp only [Deep,hex,rv,normal,V.z] at x ⊢ <;> omega

theorem increasing (t : toward v d w) :
    normal v d=normal w d ∧ 1≤normal w (prev d)-normal v (prev d) := by
  cases d <;> simp only [toward,prev,normal,V.z] at t ⊢ <;> omega

theorem reverses (a : Division (hex s) ps) (m : p∈ps) (n : q∈ps) (e : p≠q)
    (z : Stop s ps v) (x : Flanks p q v d) (y : Flanks q p w i) :
    i=rev d ∧ toward v d w := by
  obtain ⟨r,t⟩ := uniqueLine a m n e x y.flip
  have b := y.flip
  rw [r] at b
  have f := congrArg rev r
  rw [flipDir] at f
  refine ⟨f,?_⟩
  have k : ahead v d (step w i) := t.resolve_right (fun h => noKnot a m n b x h z)
  subst i
  rcases k with rfl|k
  · simpa only [flipDir] using backward (Weave.along w (rev d))
  cases d <;> simp only [step,rev,toward,V.z] at k ⊢ <;> omega

theorem crosses (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps) (z : v∈c.nodes)
    (x : rightLeft v p q d) (y : rightLeft w q p i) :
    i=rev d ∧ toward (rv v) d (rv w) ∧ normal (rv v) d=normal (rv w) d ∧
    1≤normal (rv w) (prev d)-normal (rv v) (prev d) := by
  obtain ⟨e,u⟩ := (flipSign _ _ _ _).mp x
  obtain ⟨f,t⟩ := reverses a.toDivision m n e (nodeStop a z) u ((flipSign _ _ _ _).mp y).2
  have r := congrArg rd f
  rw [dd,reflectOpposite,dd] at r
  have k := trv t
  rw [dd] at k
  exact ⟨r,k,increasing k⟩

end Turn73

/- 2. Beams -/
open Poly hiding L R step
open HalfNet hiding start
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72
namespace Turn73
set_option maxHeartbeats 3500000
variable {s : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {i j d : D} {r : Nat} {vs : List V} {M : V → Word}


theorem interpolate {x : V} (a : Flanks p q v d) (b : Flanks q p w (rev d))
    (i : ahead v d x) (j : toward x d w) : Flanks p q x d := by
  rcases i with rfl|i
  · exact a
  cases d <;> simp only [Flanks,toward,Box.has,A,B,rev,nxt,V.z] at a b i j ⊢ <;> omega

theorem between (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps) (z : v∈c.nodes)
    (x : rightLeft v p q d) {d' : D} (y : rightLeft w q p d') :
    Wall (gate ps) v (rd d) w := by
  obtain ⟨e,u⟩ := (flipSign _ _ _ _).mp x
  have l := ((flipSign _ _ _ _).mp y).2
  obtain ⟨f,t⟩ := reverses a.toDivision m n e (nodeStop a z) u l
  rw [f] at l
  exact ⟨t,fun _ i j => ((interpolate u l i j).cut a.toDivision m n e).2⟩

theorem beyond (a : Division (hex s) ps) (x : Deep (hex s) v) (y : ¬Deep (hex s) w)
    (j : toward v d w) : Beam (gate ps) w d := by
  intro u i l
  have b := a.cap l
  apply y
  rcases i with rfl|i
  · cases d <;> simp only [Deep,hex,both,Box.has,A,B,rev,nxt,V.z,toward] at x b j ⊢ <;> omega
  cases d <;> simp only [Deep,hex,both,Box.has,A,B,rev,nxt,V.z,toward] at x b j i ⊢ <;> omega

theorem firstLeg (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps) (z : v∈c.nodes)
    (x : rightLeft v p q d) (b : Next s q p) :
    ∃w,¬Deep (hex s) w ∧ toward (rv v) d (rv w) ∧
      normal (rv v) d=normal (rv w) d ∧ 1≤normal (rv w) (prev d)-normal (rv v) (prev d) ∧
      Beam (gate ps) v (rd d) := by
  obtain ⟨e,w,i,h,y⟩ := b
  have u : rightLeft w q p (rd i) := (flipSign _ _ _ _).mpr ⟨e,by rw [dd];exact y⟩
  have t := between a m n z x u
  obtain ⟨_,g,l,j⟩ := crosses a m n z x u
  exact ⟨w,h,g,l,j,t.far (beyond a.toDivision ((a.placed _ List.mem_cons_self).core _ z) h t.1)⟩

/-- A trace uses a numbered polygon side and either ends on the rim
or continues straight across the oppositely directed side. -/
inductive Trace (ps ys : List Box) (vs : List V) (M : V → Word) (r : Nat)
    (D0 : V → Box → D) (d : D) : V → Prop
  | rim {v p q} : v∈vs → p∈ps → q∈ps → around (M v) (pos ys p) (pos ys q) →
      D0 v p=d → pos ys p<r → pos ys q=(pos ys p+1)%r → Trace ps ys vs M r D0 d v
  | via {v p q w} : v∈vs → p∈ps → q∈ps → around (M v) (pos ys p) (pos ys q) →
      D0 v p=d → w∈vs → around (M w) (pos ys q) (pos ys p) →
      Trace ps ys vs M r D0 d w → Trace ps ys vs M r D0 d v

variable {D0 : V → Box → D}
def ReadsDir (ps ys : List Box) (vs : List V) (M : V → Word) (D0 : V → Box → D) :=
  ∀v∈vs,∀p∈ps,∀q∈ps,around (M v) (pos ys p) (pos ys q) → rightLeft v p q (D0 v p)

theorem traceBeam (h : Complex s k ps c f) (o : Marking s k ps c f r ys vs M)
    (a : ReadsDir ps ys vs M D0) (x : Trace ps ys vs M r D0 d v) : Beam (gate ps) v (rd d) := by
  induction x with
  | rim j m n b t i l =>
    rw [←t]
    obtain ⟨_,_,_,_,_,z⟩ := firstLeg h.input.placed m n (o.sites.mem_iff.mpr j)
      (a _ j _ m _ n b) ((o.onRim _ m _ n).mpr ⟨i,l⟩)
    exact z
  | via j m n b t u e _ ih =>
    have l := between h.input.placed m n (o.sites.mem_iff.mpr j)
      (a _ j _ m _ n b) (a _ u _ n _ m e)
    rw [t] at l
    exact l.far ih

theorem uncluttered (t : Floor69.Range k) (g : Dissection s k ps)
    (h : Complex s k ps c f) (o : Marking s k ps c f r ys vs M)
    (a : ReadsDir ps ys vs M D0) (z : v∈vs) (b : Trace ps ys vs M r D0 d v) :
    ¬Trace ps ys vs M r D0 (rev d) v ∧
      ¬(Trace ps ys vs M r D0 (nxt (nxt d)) v ∧ Trace ps ys vs M r D0 (rev (nxt d)) v) := by
  have e := (h.input.placed.placed _ List.mem_cons_self).core _ (o.sites.mem_iff.mpr z)
  have u := Floor69.clean t g
  have l := traceBeam h o a b
  constructor
  · intro j
    have w := traceBeam h o a j
    rw [reflectOpposite] at w
    exact u.1 ⟨_,e,_,l,w⟩
  rintro ⟨i,j⟩
  have x := traceBeam h o a i
  have y := traceBeam h o a j
  rw [show rd (nxt (nxt d))=rev (nxt (rd d)) by cases d <;> rfl] at x
  rw [show rd (rev (nxt d))=nxt (nxt (rd d)) by cases d <;> rfl] at y
  exact u.2 _ e _ l ⟨y,x⟩
end Turn73

/- 3. Readings -/
open Poly hiding L R step
open HalfNet hiding start
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72
namespace Turn73
set_option maxHeartbeats 3500000
variable {s : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {i j d : D} {r : Nat} {vs : List V} {M : V → Word}

variable {D0 : V → Box → D}

theorem chooseDirs (h : Complex s k ps c f) (o : Marking s k ps c f r ys vs M) :
    ∃D0,ReadsDir ps ys vs M D0 := by
  classical
  have select (v p) : ∃d, v∈vs → p∈ps → ∀q∈ps,around (M v) (pos ys p) (pos ys q) → rightLeft v p q d := by
    by_cases g : v∈vs ∧ p∈ps ∧ ∃q∈ps,around (M v) (pos ys p) (pos ys q)
    · obtain ⟨i,m,u,l,k⟩ := g
      have j := o.sites.mem_iff.mpr i
      obtain ⟨d,t⟩ := (o.reflected _ j _ m _ l).mp k
      refine ⟨d,?_⟩
      intro _ _ q n b
      obtain rfl := singleNext h.input.placed.toDivision m l n
        ((o.side _ j _ m _ l).mp k) ((o.side _ j _ m _ n).mp b)
      exact t
    exact ⟨E,fun i m q n b => (g ⟨i,m,q,n,b⟩).elim⟩
  exact ⟨fun v p => Classical.choose (select v p),fun v j p m => Classical.choose_spec (select v p) j m⟩

theorem stepAngle (a : Division (hex s) ps) (l : u∈ps) (m : p∈ps) (n : q∈ps)
    (x : rightLeft v u p i) (y : rightLeft v p q j) :
    code j=(code i+gap p v)%6 := by
  obtain ⟨b,k⟩ := (flipSign _ _ _ _).mp x
  obtain ⟨e,t⟩ := (flipSign _ _ _ _).mp y
  have c : sideAt p v (rd j) := ⟨t.1,fun z => e (a.one m n z t.2)⟩
  have g : exitSide p v (rd i) := ⟨k.2,fun z => b (a.one l m k.1 z)⟩
  exact codeSpan ((atSide (a.ok _ m) c).arc _ g)

def arrow (ys : List Box) (M : V → Word) (v : V) (p q : Box) :=
  around (M v) (pos ys p) (pos ys q)
def outsideArc (r : Nat) (ys : List Box) (p q : Box) :=
  pos ys p<r ∧ pos ys q=(pos ys p+1)%r

theorem boundarySite (h : Complex s k ps c f) (o : Marking s k ps c f r ys vs M)
    (m : p∈ps) (n : q∈ps) (e : outsideArc r ys p q) :
    ∃v∈vs,arrow ys M v p q := by
  have y := (o.onRim _ m _ n).mpr e
  obtain ⟨t,u,x,_,b,_,j⟩ := h.polygons _ m _ n (h.input.ring.links _ n _ m y).2.2.symm
  have l := j none ⟨trivial,y⟩
  subst u
  cases t with
  | none => exact (b rfl).elim
  | some v => exact ⟨v,o.sites.mem_iff.mp x.1,(o.side _ x.1 _ m _ n).mpr x.2⟩

theorem signedArc (h : Complex s k ps c f) (o : Marking s k ps c f r ys vs M)
    (a : ReadsDir ps ys vs M D0) (z : 0<s) (m : p∈ps) (n : q∈ps) (l : u∈ps)
    (x : outsideArc r ys q p) (y : outsideArc r ys p u)
    (i : v∈vs) (j : w∈vs) (t : arrow ys M v q p) (b : arrow ys M w p u) :
    arclength s p=(3-total c p)*s+normal (rv w) (D0 w p)-normal (rv v) (D0 v q) := by
  have k := a _ i _ n _ m t
  have g := a _ j _ m _ l b
  have B := boundaryFormula h z m n l ((o.onRim _ n _ m).mpr x) ((o.onRim _ m _ l).mpr y)
    ((flipSign _ _ _ _).mp k).2 ((flipSign _ _ _ _).mp g).2
  rw [(line h.input.placed.toDivision n m k).2,(line h.input.placed.toDivision m l g).1] at B
  omega

theorem headOuter (g : Dissection s k ps) (h : Complex s k ps c f) (o : Marking s k ps c f r ys vs M)
    (m : p∈ps) : pos ys p<r ↔ Outer s p := by
  constructor
  · intro i
    have j : (pos ys p+1)%r<ys.length := by
      have := Nat.mod_lt (pos ys p+1) (show 0<r by omega)
      have := o.tiles.length_eq
      have := g.count
      have := o.count
      omega
    let q := ys[(pos ys p+1)%r]
    have t : ys[(pos ys p+1)%r]?=some q := List.getElem?_eq_getElem j
    have n : q∈ps := o.tiles.mem_iff.mpr (List.mem_iff_getElem?.mpr ⟨_,t⟩)
    have y := number (o.tiles.nodup_iff.mp h.input.placed.toDivision.nodup) t
    exact (h.input.ring.links _ n _ m ((o.onRim _ m _ n).mpr ⟨i,y⟩)).2.1
  intro u
  obtain ⟨q,n,x⟩ := h.input.ring.arrive _ m u
  exact ((o.onRim _ m _ n).mp x).1
end Turn73

/- 4. Bounds -/
open Poly hiding L R step
open HalfNet hiding start
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72
namespace Turn73
set_option maxHeartbeats 3500000
variable {s : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {i j d : D} {r : Nat} {vs : List V} {M : V → Word}

variable {D0 : V → Box → D}
open scoped Classical

/-- The two places where an interface can write a bound on a tile. -/
def written (ps ys : List Box) (vs : List V) (M : V → Word) (D0 : V → Box → D)
    (p : Box) (d : D) :=
  ∃v∈vs,∃q∈ps,(arrow ys M v p q ∧ D0 v p=d) ∨ (arrow ys M v q p ∧ rev (D0 v q)=d)

noncomputable def envelope (s : Int) (p : Box) (G : D → Prop) (d : D) :=
  if G d then H p (rd d) else s

theorem revRight (a : Division (hex s) ps) (m : p∈ps) (n : q∈ps)
    (e : p≠q) (b : Flanks p q v d) (l : rightLeft w q p i) :
    rev i=rd d := by
  have y := (uniqueLine a m n e b ((flipSign _ _ _ _).mp l).2.flip).1
  rw [←y,reflectOpposite,dd]

theorem writePositive (h : Complex s k ps c f) (o : Marking s k ps c f r ys vs M)
    (a : ReadsDir ps ys vs M D0) (m : p∈ps) (d : D)
    (l : 0<length p (rd d)) (e : H p (rd d)<s) : written ps ys vs M D0 p d := by
  have g := h.input.placed.toDivision
  have ok := g.ok _ m
  have w := begins ok l
  have b : both (hex s) (start p (rd d)) (rd d) := by
    by_cases t : Deep (hex s) (start p (rd d))
    · exact allGates t _
    exact (inward ok (g.sub m) ⟨l,e,t⟩).2.1
  obtain ⟨q,n,z⟩ := g.get b.2
  have ne : p≠q := fun k => w.2 (k.symm ▸ z)
  have t : Flanks p q (start p (rd d)) (rd d) := ⟨w.1,z⟩
  obtain ⟨x,y,u,j,c0,_,_⟩ := h.polygons _ m _ n ⟨ne,_,_,t⟩
  cases x with
  | some v =>
    have k := o.sites.mem_iff.mp u.1
    have i := (o.side _ u.1 _ m _ n).mpr u.2
    have r0 := a _ k _ m _ n i
    have eq := congrArg rd (uniqueLine g m n ne t ((flipSign _ _ _ _).mp r0).2).1
    rw [dd,dd] at eq
    exact ⟨v,k,q,n,.inl ⟨i,eq⟩⟩
  | none =>
    cases y with
    | none => exact (c0 rfl).elim
    | some v =>
      have k := o.sites.mem_iff.mp j.1
      have i := (o.side _ j.1 _ n _ m).mpr j.2
      have eq := revRight g m n ne t (a _ k _ n _ m i)
      rw [dd] at eq
      exact ⟨v,k,q,n,.inr ⟨i,eq⟩⟩

theorem supports (h : Complex s k ps c f) (o : Marking s k ps c f r ys vs M)
    (a : ReadsDir ps ys vs M D0) (m : p∈ps) (d : D) :
    let B := envelope s p (written ps ys vs M D0 p)
    H p (rd d)≤B d ∧ B d≤s ∧ (0<length p (rd d) → B d=H p (rd d)) := by
  have x := leSupport (h.input.placed.sub m) (rd d)
  simp only [envelope]
  split
  · exact ⟨Int.le_refl _,x,fun _ => rfl⟩
  next t =>
    refine ⟨x,Int.le_refl _,fun e => ?_⟩
    have : ¬H p (rd d)<s := fun j => t (writePositive h o a m d e j)
    omega

theorem exactRegion (ok : p.ok) (B : D → Int) (l : ∀d,H p (rd d)≤B d)
    (t : ∀d,0<length p (rd d) → B d=H p (rd d)) (v : V) :
    (∀d,normal (rv v) d≤B d) ↔ touch p v := by
  have tightIff : (∀d,normal (rv v) d≤H p (rd d)) ↔ touch p v := by
    constructor
    · intro h
      have := h E;have := h N;have := h L;have := h W;have := h S;have := h R
      simp only [rd,H,normal,touch,rv,V.z] at *;omega
    intro u d;cases d <;> simp only [rd,H,normal,touch,rv,V.z] at u ⊢ <;> omega
  rw [←tightIff]
  refine ⟨?_,fun k d => Int.le_trans (k d) (l d)⟩
  intro k d
  have line0 (i) (z : 0<length p i) : normal (rv v) (rd i)≤H p i := by
    have eq := t (rd i)
    rw [dd] at eq
    rw [←eq z];exact k _
  have bound (i) : normal (rv v) (rd i)≤H p i := by
    by_cases g : 0<length p i
    · exact line0 i g
    have zero : length p i=0 := by have := nonneg ok i;omega
    obtain ⟨a,b,_⟩ := skipped ok zero
    have := line0 _ a;have := line0 _ b
    have := lengthEq p i
    have identity : normal (rv v) (rd i)=normal (rv v) (rd (prev i))+normal (rv v) (rd (nxt i)) := by
      cases i <;> simp only [rd,prev,nxt,normal,V.z] <;> omega
    omega
  simpa only [dd] using bound (rd d)

end Turn73

/- 5. Unit -/
open Poly hiding L R step
open HalfNet hiding start
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72
namespace Turn73
set_option maxHeartbeats 3500000
variable {s : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {i j d : D} {r : Nat} {vs : List V} {M : V → Word}

open Mixed
variable {h : Rat} {F G : D → Int}

def unitSix (h : Rat) (F : D → Int) : Six Rat :=
  ⟨h*F E,h*F N,h*F L,h*F W,h*F S,h*F R⟩

def tile (h : Rat) (p : Box) := unitSix h (fun d => H p (rd d))

theorem tileArea (p : Box) (h : Rat) :
    Mixed.area (tile h p)=h^2*(p.area:Rat) := by
  simp only [Mixed.area,form,dot,C,tile,unitSix,H,rd,Box.area,Rat.intCast_neg,
    Rat.intCast_pow,Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_ofNat];grind

theorem tileSides (ok : p.ok) (z : 0<h) : Mixed.sides (C (tile h p)) := by
  have g (d : D) := Rat.mul_nonneg (Rat.le_of_lt z) (Rat.intCast_nonneg.mpr (nonneg ok d))
  have := g E;have := g N;have := g L;have := g W;have := g S;have := g R
  simp only [Mixed.sides,C,tile,unitSix,H,rd,length,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_neg] at *
  grind

theorem monotoneSix (z : 0<h) (l : ∀d,F d≤G d) :
    Mixed.below (unitSix h F) (unitSix h G) := by
  have u (d : D) := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr (l d)) (Rat.le_of_lt z)
  exact ⟨u _,u _,u _,u _,u _,u _⟩

theorem unitScale (z : 0<s) : 0<(1:Rat)/s ∧ ((1:Rat)/s)*s=1 := by
  have t := Rat.intCast_pos.mpr z
  have eq := Rat.div_mul_cancel (a:=1) (show (s:Rat)≠0 by grind)
  refine ⟨?_,eq⟩
  by_cases h : 0<(1:Rat)/s
  · exact h
  have := Rat.mul_le_mul_of_nonneg_right (show (1:Rat)/s≤0 by grind) (Rat.le_of_lt t)
  grind

theorem unitArea (g : Dissection s k ps) (m : p∈ps) (hs : h*s=1) :
    (k:Rat)*Mixed.area (tile h p)=6 := by
  have w := g.areas _ m
  rw [count_area _ (g.valid _ m)] at w
  have t := Rat.intCast_inj.mpr w
  simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat] at t
  rw [tileArea]
  grind

structure ModelRows (k : Nat) (x b : Six Rat) : Prop where
  polygon : Mixed.sides (C x)
  lower : Mixed.below x b
  upper : Mixed.below b Screen.ones
  equalArea : (k:Rat)*Mixed.area x=6
  positive : 0<Mixed.area x
  tangent : ∀(a : Six Rat) (T U : Rat),Mixed.sides (C a) → 0<Mixed.area a → 0<U →
    (k:Rat)*T^2≤6*Mixed.area a*U^2 → 0≤U*dot (C a) b-T
  width : k=9 → ∀i,1≤6*Drift.width i b
  perimeter : k=9 → 2≤Mixed.sum b

theorem rows (g : Dissection s k ps) (m : p∈ps) (hb : ∀d,H p (rd d)≤F d ∧ F d≤s) :
    ModelRows k (tile (1/s) p) (unitSix (1/s) F) := by
  obtain ⟨z,y⟩ := unitScale g.side
  have l := tileSides (g.valid _ m) z
  have q := monotoneSix z (fun d => (hb d).1)
  have v := monotoneSix z (fun d => (hb d).2)
  rw [show unitSix (1/s) (fun _ => s)=Screen.ones by simp only [unitSix,y,Screen.ones]] at v
  have e := unitArea g m y
  have t : 0<(k:Rat) := Rat.natCast_pos.mpr (by have := g.nontrivial;omega)
  have x : 0<Mixed.area (tile (1/s) p) := by
    by_cases b : 0<Mixed.area (tile (1/s) p)
    · exact b
    have := Rat.mul_le_mul_of_nonneg_left (show Mixed.area (tile (1/s) p)≤0 by grind) (Rat.le_of_lt t)
    grind
  refine ⟨l,q,v,e,x,fun _ _ _ b u f d => Screen.rowSmall b l q u x f t e d,?_,?_⟩
  · rintro rfl i
    exact Screen.span l q v (by grind) i
  rintro rfl
  exact (Screen.sumBound l q (w:=1) (by grind) (.inl rfl)).1 rfl
end Turn73

/- 6. Model -/
open Poly hiding L R step
open HalfNet hiding start
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72
namespace Turn73
set_option maxHeartbeats 3500000
variable {s : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {i j d : D} {r : Nat} {vs : List V} {M : V → Word}

variable {D0 : V → Box → D}

noncomputable def limitsAt (s : Int) (ps ys : List Box) (vs : List V) (M : V → Word)
    (D0 : V → Box → D) (p : Box) := envelope s p (written ps ys vs M D0 p)

/-- All constraints refer to the same list of numbered junctions. The
integer coordinates use the original side length. Area rows use side one. -/
structure Geometry (s : Int) (k : Nat) (ps : List Box) (c : Graph) (f : V → Box)
    (r : Nat) (ys : List Box) (vs : List V) (M : V → Word) (D0 : V → Box → D) : Prop where
  raw : Complex s k ps c f
  chart : Marking s k ps c f r ys vs M
  labels : ReadsDir ps ys vs M D0
  sectors : ∀v∈vs,tot ps (fun p => gap p v)=6
  angle : ∀v∈vs,∀p∈ps,pos ys p∈M v →
    1≤gap p v ∧ gap p v≤3 ∧ gap p v+bend p v=3
  turn : ∀v∈vs,∀u∈ps,∀p∈ps,∀q∈ps,arrow ys M v u p → arrow ys M v p q →
    code (D0 v p)=(code (D0 v u)+gap p v)%6
  outer : ∀p∈ps,pos ys p<r → total c p≤4
  inner : ∀p∈ps,r≤pos ys p → total c p=6 ∧ 4≤corners c p
  box : ∀v∈vs,∀d,-s<normal (rv v) d ∧ normal (rv v) d<s
  segments : ∀v∈vs,∀w∈vs,∀p∈ps,∀q∈ps,arrow ys M v p q → arrow ys M w q p →
    let d := D0 v p
    D0 w q=rev d ∧ toward (rv v) d (rv w) ∧ normal (rv v) d=normal (rv w) d ∧
      1≤normal (rv w) (prev d)-normal (rv v) (prev d)
  spokes : ∀p∈ps,∀q∈ps,outsideArc r ys p q → ∃v∈vs,arrow ys M v p q
  forbidden : ∀v∈vs,∀d,Trace ps ys vs M r D0 d v →
    ¬Trace ps ys vs M r D0 (rev d) v ∧
      ¬(Trace ps ys vs M r D0 (nxt (nxt d)) v ∧ Trace ps ys vs M r D0 (rev (nxt d)) v)
  arcs : ∀p∈ps,∀q∈ps,∀u∈ps,outsideArc r ys q p → outsideArc r ys p u →
    ∀v∈vs,∀w∈vs,arrow ys M v q p → arrow ys M w p u →
    0≤arclength s p ∧
    arclength s p=(3-total c p)*s+normal (rv w) (D0 w p)-normal (rv v) (D0 v q)
  bounds : ∀v∈vs,∀p∈ps,∀q∈ps,arrow ys M v p q →
    let B := limitsAt s ps ys vs M D0
    B p (D0 v p)=normal (rv v) (D0 v p) ∧ B q (rev (D0 v p))= -normal (rv v) (D0 v p)
  region : ∀p∈ps,∀v,(∀d,normal (rv v) d≤limitsAt s ps ys vs M D0 p d) ↔ touch p v
  rows : ∀p∈ps,ModelRows k (tile (1/s) p) (unitSix (1/s) (limitsAt s ps ys vs M D0 p))

theorem modelOf (t : Floor69.Range k) (g : Dissection s k ps) (h : Complex s k ps c f)
    (o : Marking s k ps c f r ys vs M) (a : ReadsDir ps ys vs M D0) :
    Geometry s k ps c f r ys vs M D0 := by
  have b := h.input.placed
  have node := fun v (j : v∈vs) => o.sites.mem_iff.mpr j
  have read := fun v j p m q n y => a v j p m q n y
  refine ⟨h,o,a,fun v j => aroundSix b (node v j),
    fun v j p m e => sectorAt b m (node v j) ((o.occurs _ (node v j) _ m).mp e),
    fun v j u l p m q n x y => stepAngle b.toDivision l m n (read v j u l p m x) (read v j p m q n y),
    fun _ m e => borderFour b m ((headOuter g h o m).mp e),?_,
    fun v j d => maxCoord ((b.placed _ List.mem_cons_self).core _ (node v j)) d,
    fun v i w j p m q n x y => crosses b m n (node v i) (a _ i _ m _ n x) (a _ j _ n _ m y),
    fun _ m _ n => boundarySite h o m n,fun _ j _ => uncluttered t g h o a j,
    fun _ m _ n _ l x y _ i _ j s0 t0 =>
      ⟨arcNonneg (g.valid _ m) s,signedArc h o a g.side m n l x y i j s0 t0⟩,?_,?_,?_⟩
  · intro p m i
    have e := (outsideIff g m).mp (fun z => (Nat.not_lt_of_ge i) ((headOuter g h o m).mpr z))
    exact ⟨innerSix b m e,positiveTurns t g b m e⟩
  · intro v i p m q n x
    have w : written ps ys vs M D0 p (D0 v p) := ⟨v,i,q,n,.inl ⟨x,rfl⟩⟩
    have w' : written ps ys vs M D0 q (rev (D0 v p)) := ⟨v,i,p,m,.inr ⟨x,rfl⟩⟩
    simp only [limitsAt,envelope,w,w',if_true,reflectOpposite]
    exact line b.toDivision m n (a _ i _ m _ n x)
  · intro p m v
    exact exactRegion (g.valid _ m) _ (fun d => (supports h o a m d).1)
      (fun d => (supports h o a m d).2.2) v
  exact fun _ m => rows g m (fun d => ⟨(supports h o a m d).1,(supports h o a m d).2.1⟩)

theorem realize (t : Floor69.Range k) (g : Dissection s k ps) :
    ∃c f r ys vs M D0,Geometry s k ps c f r ys vs M D0 ∧ vs.map M∈candidates r k := by
  obtain ⟨_,_,_,_,_,_,h,o⟩ := disks t g
  obtain ⟨_,a⟩ := chooseDirs h (asMarking o)
  exact ⟨_,_,_,_,_,_,_,modelOf t g h (asMarking o) a,o.listed⟩

#print axioms realize
end Turn73
