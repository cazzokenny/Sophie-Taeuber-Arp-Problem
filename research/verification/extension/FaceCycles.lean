import Plus.Work69Final

/-!
# Oriented contact faces and their triangulation

Private extension of edition 2602. Check with bash extension/check.sh
in verification after building the base library. The entry points
Fan70.seven, Fan70.eight and Fan70.nine start from Poly.Dissection.
Fan70.Complex specifies the exact properties proved. Generation of an
exhaustive list of isomorphism classes is a further problem.
-/

/- 1. Orbit -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45
open Weave Dual69
namespace Face70
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps : List Box} {p q h : Box} {v w x y : V} {i j d : D}
variable {c : Graph} {e r : Net45.Edge}

/-- A directed walk around a junction. A sector occupied by the current
tile does not require a step. -/
inductive Around (ps : List Box) (v : V) (p : Box) : Box → Prop
  | start : Around ps v p p
  | more {q h : Box} : Around ps v p q → q∈ps → h∈ps → Follows v q h → Around ps v p h

theorem preceding (v : V) (d : D) : A v (prev d)=B v d := by
  cases d <;> rfl

/-- A forward-closed property is carried from sector d to sector prev d.
Six applications include the full circle even when consecutive sectors
have the same label. -/
theorem six {f : D → Prop} (move : ∀i,f i → f (prev i)) {i j : D} (a : f i) : f j := by
  have h1 := move _ a
  have h2 := move _ h1
  have h3 := move _ h2
  have h4 := move _ h3
  have h5 := move _ h4
  cases i <;> cases j <;> simp only [prev] at * <;> assumption

theorem orbit (a : Atlas (hex s) ps [c]) (l : v∈c.nodes)
    (m : p∈ps) (n : q∈ps) (u : touch p v) (t : touch q v) :
    Around ps v p q := by
  have g := a.toDivision
  have available (r : Box) (z : r∈ps) (b : touch r v) : ∃d,r.has (A v d) := by
    obtain ⟨_,_,_,f,_⟩ := (a.placed _ List.mem_cons_self).reduced _ l
    have h : ¬Deep r v := fun k => (a.part List.mem_cons_self f).2 ⟨_,z,allGates k _⟩
    obtain ⟨d,e⟩ := entry (g.ok _ z) b h
    exact ⟨_,e.1⟩
  let okay := fun i => ∃r∈ps,r.has (A v i) ∧ Around ps v p r
  have move (i : D) (u : okay i) : okay (prev i) := by
    obtain ⟨r,j,b,h⟩ := u
    obtain ⟨o,t,w⟩ := g.get (allGates ((a.placed _ List.mem_cons_self).core _ l) i).2
    refine ⟨o,t,by rw [preceding];exact w,?_⟩
    by_cases z : r=o
    · rwa [←z]
    exact .more h j t ⟨z,i,b,w⟩
  obtain ⟨i,b⟩ := available _ m u
  obtain ⟨j,d⟩ := available _ n t
  obtain ⟨r,z,f,h⟩ := six (f:=okay) move (i:=i) (j:=j) ⟨p,m,b,.start⟩
  rwa [g.one n z d f]

structure Loop (ps : List Box) (v : V) : Prop where
  extent : 3≤valence ps v ∧ valence ps v≤6
  ends : ∀p∈ps,∀q∈ps,Follows v p q → touch p v ∧ touch q v ∧ Neighbors p q
  leave : ∀p∈ps,touch p v → ∃q∈ps,Follows v p q
  arrive : ∀p∈ps,touch p v → ∃q∈ps,Follows v q p
  forwards : ∀p∈ps,∀q∈ps,∀h∈ps,Follows v p q → Follows v p h → q=h
  backwards : ∀p∈ps,∀q∈ps,∀h∈ps,Follows v q p → Follows v h p → q=h
  connected : ∀p∈ps,∀q∈ps,touch p v → touch q v → Around ps v p q

theorem endsOf (u : Follows v p q) : touch p v ∧ touch q v ∧ Neighbors p q := by
  obtain ⟨x,d,b⟩ := u
  exact ⟨atEnd d b.1,atEnd (nxt (nxt (rev d))) b.2,x,v,d,b⟩

theorem loop (a : Atlas (hex s) ps [c]) (l : v∈c.nodes) : Loop ps v :=
  ⟨(sectors a l).2,fun _ _ _ _ => endsOf,fun _ m => leaves a l m,fun _ m => arrives a l m,
    fun _ m _ n _ j => singleNext a.toDivision m n j,
    fun _ m _ n _ j => singlePrev a.toDivision m n j,
    fun _ m _ n => orbit a l m n⟩
end Face70

/- 2. Darts -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45
open Weave Dual69
namespace Face70
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps : List Box} {p q h : Box} {v w x y : V} {i j d : D}
variable {c : Graph} {e r : Net45.Edge}

/-- On a run, the two directed contacts are read at opposite ends. -/
theorem oppositeEnd (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps)
    (l : e∈c.edges) (h : Labeled p q e) : Flanks q p e.b (rev e.dir) := by
  have u := (maximal a l).2.1.1
  have last : toward (step e.b (rev e.dir)) e.dir e.b := by
    have y := backward (Weave.along e.b (rev e.dir))
    rwa [flipDir] at y
  have w : ahead e.a e.dir (step e.b (rev e.dir)) := by
    rcases afterStep (backward u.dir) with z|z
    · exact .inl z.symm
    have y := backward z
    rw [flipDir] at y
    exact .inr y
  have f := (travelPair a.toDivision m n u h w last).flip
  rwa [show step (step e.b (rev e.dir)) e.dir=e.b by
    cases e with | mk x y i => cases i <;> simp [step,rev]] at f

/-- The only exterior face is denoted by none, even with several
distinct spokes at the same boundary coordinate. -/
abbrev Face := Option V
def valid (c : Graph) : Face → Prop
  | none => True
  | some v => v∈c.nodes

def incident (s : Int) (p : Box) : Face → Prop
  | none => Outer s p
  | some v => touch p v

def stepOn (s : Int) (p q : Box) : Face → Prop
  | none => Next s p q
  | some v => Follows v p q

def Dart (s : Int) (c : Graph) (p q : Box) (t : Face) :=
  valid c t ∧ stepOn s p q t

variable {t u : Face}

theorem mark (a : Atlas (hex s) ps [c]) (d : Dart s c p q t) :
    ∃v, Stop s ps v ∧ Follows v p q ∧
      ((t=none ∧ ¬Deep (hex s) v) ∨ (t=some v ∧ Deep (hex s) v)) := by
  cases t with
  | none =>
    obtain ⟨_,j,w,i,x,l⟩ := d
    exact ⟨w,.inl x,⟨j,i,l⟩,.inl ⟨rfl,x⟩⟩
  | some v =>
    exact ⟨v,nodeStop a d.1,d.2,.inr ⟨rfl,(a.placed _ List.mem_cons_self).core _ d.1⟩⟩

theorem sameStop (g : Division (hex s) ps) (m : p∈ps) (n : q∈ps)
    (f : Follows v p q) (l : Follows w p q) (x : Stop s ps v) (y : Stop s ps w) :
    v=w := by
  obtain ⟨b,d,a⟩ := f
  obtain ⟨_,i,z⟩ := l
  obtain ⟨rfl,(r|r)|r⟩ := uniqueLine g m n b a z
  · exact r
  · exact (noKnot g m n a z r y).elim
  exact (noKnot g m n z a r x).elim

theorem unique (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps)
    (b : Dart s c p q t) (d : Dart s c p q u) : t=u := by
  obtain ⟨v,x,h,l⟩ := mark a b
  obtain ⟨w,y,z,r⟩ := mark a d
  have := sameStop a.toDivision m n h z x y
  subst w
  grind

def port (c : Graph) (v : V) := if v∈c.nodes then some v else none

theorem portDart (h : Deep (hex s) v ↔ v∈c.nodes)
    (l : Follows v p q) : Dart s c p q (port c v) := by
  unfold port
  split
  next b => exact ⟨b,l⟩
  next b =>
    obtain ⟨y,d,t⟩ := l
    exact ⟨trivial,y,v,d,fun z => b (h.mp z),t⟩

theorem endpoints (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps)
    (l : e∈c.edges) (h : Labeled p q e) :
    Dart s c p q (port c e.a) ∧ Dart s c q p (port c e.b) ∧ port c e.a ≠ port c e.b := by
  have b := a.placed _ List.mem_cons_self
  have z := b.ends _ l
  have x := paired a l m n h
  refine ⟨portDart z.1 ⟨x,e.dir,h⟩,
    portDart z.2 ⟨Ne.symm x,_,oppositeEnd a m n l h⟩,?_⟩
  have j := b.anchor _ l
  have k := away (b.ok _ l).2
  unfold port
  split <;> split <;> grind

theorem bothFaces (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps)
    (h : Neighbors p q) : ∃t u, Dart s c p q t ∧ Dart s c q p u ∧ t≠u := by
  obtain ⟨e,l,b|b⟩ := (touching a m n).mp h
  · exact ⟨_,_,endpoints a m n l b⟩
  obtain ⟨x,y,z⟩ := endpoints a n m l b
  exact ⟨_,_,y,x,Ne.symm z⟩

theorem twinFaces (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps)
    (b : Dart s c p q t) (d : Dart s c q p u) : t≠u := by
  obtain ⟨_,_,h,_⟩ := mark a b
  obtain ⟨i,j,x,y,z⟩ := bothFaces a m n (endsOf h).2.2
  rwa [unique a m n b x,unique a n m d y]

end Face70

/- 3. Slices -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45
open Weave Dual69
open Face70
namespace Fan70
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps : List Box} {p q h b d : Box} {v w : V}
variable {c : Graph} {f : V → Box}

/-- A triangle is identified by its junction and the directed edge
opposite the chosen tile. Its ordered vertices are (f v, b, d). -/
def Slice (ps : List Box) (f : V → Box) (v : V) (b d : Box) :=
  b∈ps ∧ d∈ps ∧ b≠f v ∧ d≠f v ∧ Follows v b d

def Uses (f : V → Box) (v : V) (b d p q : Box) :=
  (p=f v ∧ q=b) ∨ (p=b ∧ q=d) ∨ (p=d ∧ q=f v)

def Wing (f : V → Box) (v : V) (p q : Box) :=
  Follows v p q ∨ Dual69.Dart f v p q ∨ Dual69.Dart f v q p

theorem wingOf (a : Atlas (hex s) ps [c]) (g : Fans ps c f) (l : v∈c.nodes)
    (z : Slice ps f v b d) (t : Uses f v b d p q) : Wing f v p q := by
  obtain ⟨m,n,h,k,u⟩ := z
  obtain ⟨i,r⟩ := g v l
  obtain ⟨x,y,_⟩ := endsOf u
  rcases t with ⟨aa,bb⟩|⟨aa,bb⟩|⟨aa,bb⟩ <;> subst p <;> subst q
  · by_cases b0 : Follows v (f v) b
    · exact .inl b0
    refine .inr (.inl ⟨rfl,Ne.symm h,r,x,?_⟩)
    rintro ⟨j,t|t⟩
    · exact b0 ⟨Ne.symm h,j,t⟩
    exact k (singleNext a.toDivision m n i u ⟨h,j,t⟩)
  · exact .inl u
  by_cases d0 : Follows v d (f v)
  · exact .inl d0
  refine .inr (.inr ⟨rfl,Ne.symm k,r,y,?_⟩)
  rintro ⟨j,t|t⟩
  · exact h (singlePrev a.toDivision n m i u ⟨Ne.symm k,j,t⟩)
  exact d0 ⟨k,j,t⟩

theorem Wing.ends (a : Wing f v p q) : touch p v ∧ touch q v := by
  rcases a with t|⟨_,_,x,y,_⟩|⟨_,_,y,x,_⟩
  · exact ⟨(endsOf t).1,(endsOf t).2.1⟩
  · exact ⟨x,y⟩
  exact ⟨x,y⟩

theorem Wing.ne (a : Wing f v p q) : p≠q := by
  rcases a with t|t|t
  · exact t.1
  · exact t.2.1
  exact Ne.symm t.2.1

theorem Wing.notRev (a : Atlas (hex s) ps [c]) (l : v∈c.nodes)
    (m : p∈ps) (n : q∈ps) (t : Wing f v p q) : ¬Follows v q p := by
  intro z
  rcases t with x|x|x
  · exact unpaired a.toDivision m n x z (nodeStop a l)
  · exact unused a.toDivision m n x.2 (endsOf z).2.2.symm
  exact unused a.toDivision n m x.2 (endsOf z).2.2

theorem fromWing (a : Atlas (hex s) ps [c]) (l : v∈c.nodes)
    (m : p∈ps) (n : q∈ps) (t : Wing f v p q) :
    ∃b d,Slice ps f v b d ∧ Uses f v b d p q := by
  have x := t.ends
  have y := Wing.notRev a l m n t
  by_cases i : p=f v
  · obtain ⟨r,z,h⟩ := leaves a l n x.2
    have j : r≠p := by rintro rfl;exact y h
    exact ⟨_,_,⟨n,z,by rw [←i];exact Ne.symm t.ne,by rw [←i];exact j,h⟩,.inl ⟨i,rfl⟩⟩
  by_cases j : q=f v
  · obtain ⟨r,z,h⟩ := arrives a l m x.1
    have u : r≠q := by rintro rfl;exact y h
    exact ⟨_,_,⟨z,m,by rw [←j];exact u,i,h⟩,.inr (.inr ⟨rfl,j⟩)⟩
  rcases t with x|x|x
  · exact ⟨_,_,⟨m,n,i,j,x⟩,.inr (.inl ⟨rfl,rfl⟩)⟩
  · exact (i x.1.symm).elim
  exact (j x.1.symm).elim

theorem uniqueSlice (a : Atlas (hex s) ps [c]) {b' d' : Box}
    (x : Slice ps f v b d) (y : Slice ps f v b' d')
    (u : Uses f v b d p q) (t : Uses f v b' d' p q) : b=b' ∧ d=d' := by
  obtain ⟨m,n,j,k,h⟩ := x
  obtain ⟨r,o,i,l,w⟩ := y
  have k1 (z : b=b') : d=d' := by subst b';exact singleNext a.toDivision m n o h w
  have k2 (z : d=d') : b=b' := by subst d';exact singlePrev a.toDivision n m r h w
  unfold Uses at u t
  grind

theorem uniqueSite (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps)
    (i : v∈c.nodes) (j : w∈c.nodes) (t : Wing f v p q) (u : Wing f w p q) : v=w := by
  have x := t.ends
  have y := u.ends
  rcases t with b|b|b
  · rcases u with h|h|h
    · exact sameStop a.toDivision m n b h (nodeStop a i) (nodeStop a j)
    · exact (isolated a.toDivision m n h.2 x.1 x.2).symm
    exact (isolated a.toDivision n m h.2 x.2 x.1).symm
  · exact isolated a.toDivision m n b.2 y.1 y.2
  exact isolated a.toDivision n m b.2 y.2 y.1

end Fan70

/- 4. Disjoint -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45
open Weave Dual69
open Face70
namespace Fan70
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps : List Box} {p q h b d : Box} {v w : V}
variable {c : Graph} {f : V → Box}

/-- A triangular face is indexed by the junction and its one
oriented side opposite the center. None denotes the exterior. -/
abbrev Region := Option (V × Box × Box)
def Claim (s : Int) (ps : List Box) (c : Graph) (f : V → Box)
    (p q : Box) : Region → Prop
  | none => Next s p q
  | some (v,b,d) => v∈c.nodes ∧ Slice ps f v b d ∧ Uses f v b d p q

variable {t u : Region}

theorem notOuter (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps)
    (i : v∈c.nodes) (x : Wing f v p q) (y : Next s p q) : False := by
  have z : Face70.Dart s c p q none := ⟨trivial,y⟩
  rcases x with x|x|x
  · have b : Face70.Dart s c p q (some v) := ⟨i,x⟩
    have := Face70.unique a m n z b
    contradiction
  · obtain ⟨t,w,j,_,u⟩ := y
    exact unused a.toDivision m n x.2 ⟨t,w,j,u⟩
  obtain ⟨t,w,j,_,u⟩ := y
  exact unused a.toDivision n m x.2 (Neighbors.symm ⟨t,w,j,u⟩)

theorem uniqueClaim (a : Atlas (hex s) ps [c]) (g : Fans ps c f)
    (m : p∈ps) (n : q∈ps)
    (x : Claim s ps c f p q t) (y : Claim s ps c f p q u) : t=u := by
  rcases t with _|⟨v,b,d⟩ <;> rcases u with _|⟨w,i,j⟩
  · rfl
  · exact (notOuter a m n y.1 (wingOf a g y.1 y.2.1 y.2.2) x).elim
  · exact (notOuter a m n x.1 (wingOf a g x.1 x.2.1 x.2.2) y).elim
  have eq := uniqueSite a m n x.1 y.1 (wingOf a g x.1 x.2.1 x.2.2) (wingOf a g y.1 y.2.1 y.2.2)
  subst w
  obtain ⟨rfl,rfl⟩ := uniqueSlice a x.2.1 y.2.1 x.2.2 y.2.2
  rfl

theorem claimOfWing (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps)
    (i : v∈c.nodes) (x : Wing f v p q) : ∃t,Claim s ps c f p q t := by
  obtain ⟨b,d,y,z⟩ := fromWing a i m n x
  exact ⟨some (v,b,d),i,y,z⟩

theorem claimOf (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps)
    (x : Adj c f p q) : ∃t,Claim s ps c f p q t := by
  rcases x with x|⟨v,i,x⟩|⟨v,i,x⟩
  · obtain ⟨t,_,u,_⟩ := bothFaces a m n x
    cases t with
    | none => exact ⟨none,u.2⟩
    | some v => exact claimOfWing a m n u.1 (.inl u.2)
  · exact claimOfWing a m n i (.inr (.inl x))
  exact claimOfWing a m n i (.inr (.inr x))

theorem claimAdj (a : Atlas (hex s) ps [c]) (g : Fans ps c f)
    (x : Claim s ps c f p q t) : Adj c f p q := by
  rcases t with _|⟨v,b,d⟩
  · obtain ⟨y,w,i,_,r⟩ := x
    exact .inl ⟨y,w,i,r⟩
  rcases wingOf a g x.1 x.2.1 x.2.2 with h|h|h
  · exact .inl (endsOf h).2.2
  · exact .inr (.inl ⟨v,x.1,h⟩)
  exact .inr (.inr ⟨v,x.1,h⟩)

theorem oppositeClaims (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps)
    (x : Claim s ps c f p q t) (y : Claim s ps c f q p u) : t≠u := by
  rintro rfl
  rcases t with _|⟨v,b,d⟩
  · exact twinFaces (t:=none) (u:=none) a m n ⟨trivial,x⟩ ⟨trivial,y⟩ rfl
  have z := x.2.1
  have i := z.2.2.1
  have j := z.2.2.2.1
  have u := z.2.2.2.2.1
  have r := x.2.2
  have l := y.2.2
  unfold Uses at r l
  grind

theorem exactCover (a : Atlas (hex s) ps [c]) (g : Fans ps c f)
    (m : p∈ps) (n : q∈ps) :
    Adj c f p q ↔ ∃t, Claim s ps c f p q t ∧ ∀u,Claim s ps c f p q u → u=t := by
  constructor
  · intro h
    obtain ⟨t,x⟩ := claimOf a m n h
    exact ⟨t,x,fun _ y => uniqueClaim a g m n y x⟩
  rintro ⟨_,x,_⟩
  exact claimAdj a g x
end Fan70

/- 5. Census -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45
open Weave Dual69
open Face70
namespace Fan70
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps : List Box} {p q h b d : Box} {v w : V}
variable {c : Graph} {f : V → Box}

noncomputable def volume (ps : List Box) (f : V → Box) (v : V) :=
  tot ps (fun b => tot ps (fun d => tag (Slice ps f v b d)))

theorem oneRow (a : Atlas (hex s) ps [c]) (g : Fans ps c f)
    (l : v∈c.nodes) (m : p∈ps) :
    tot ps (fun q => tag (Slice ps f v p q)) =
    tag (touch p v)-tag (f v=p)-tag (Follows v p (f v)) := by
  obtain ⟨n,x⟩ := g _ l
  have u := a.toDivision
  rw [once u.nodup _ (fun _ i _ j y z => singleNext u m i j y.2.2.2.2 z.2.2.2.2)]
  by_cases b : f v=p
  · have h : ¬(∃q∈ps,Slice ps f v p q) := by rintro ⟨_,_,_,_,i,_⟩;exact i b.symm
    rw [no h,yes b,yes (b ▸ x : touch p v),no (show ¬Follows v p (f v) from fun t => t.1 b.symm)]
    decide
  rw [no b]
  by_cases y : Follows v p (f v)
  · have h : ¬(∃q∈ps,Slice ps f v p q) := by
      rintro ⟨q,i,_,_,_,j,z⟩
      exact j (singleNext u m i n z y)
    rw [no h,yes y,yes (endsOf y).1]
    decide
  rw [no y,Int.sub_zero,Int.sub_zero]
  apply congrArg tag
  apply propext
  constructor
  · rintro ⟨_,_,_,_,_,_,z⟩
    exact (endsOf z).1
  intro t
  obtain ⟨q,i,h⟩ := leaves a l m t
  exact ⟨q,i,m,i,Ne.symm b,fun e => y (e ▸ h),h⟩

theorem perJunction (a : Atlas (hex s) ps [c]) (g : Fans ps c f) (l : v∈c.nodes) :
    volume ps f v=valence ps v-2 := by
  obtain ⟨n,x⟩ := g _ l
  rw [volume,changeTot (fun p i => oneRow a g l i),subTot,subTot,Net45.delta a.toDivision.nodup,
    yes n,(nextNeighbor a l n x).2,valence]
  omega

theorem triangleCensus (g : Dissection s k ps) (a : Atlas (hex s) ps [c])
    (u : Fans ps c f) : tot c.nodes (volume ps f)=2*k-c.r-2 := by
  rw [changeTot (fun v l => perJunction a u l)]
  exact (budgets g a).2.2.1

theorem euler (g : Dissection s k ps) (a : Atlas (hex s) ps [c])
    (u : Fans ps c f) :
    2*(ps.length:Int)-tot ps (augDegree ps c f)+2*tot c.nodes (volume ps f)=2 := by
  rw [triangleCensus g a u,augCount g a u,g.count]
  omega

end Fan70

/- 6. Bridge -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45
open Weave Dual69
open Face70
namespace Fan70
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps : List Box} {p q h b d : Box} {v w : V}
variable {c : Graph} {f : V → Box}

/-- A coloring of triangles is constant across internal edges. There
is no condition along an edge incident with the exterior. -/
def Glued (ps : List Box) (c : Graph) (f : V → Box) (F : V → Box → Box → Prop) :=
  ∀v∈c.nodes,∀w∈c.nodes,∀p q b d h j, Slice ps f v b d → Slice ps f w h j →
    Uses f v b d p q → Uses f w h j q p → (F v b d ↔ F w h j)

variable {F : V → Box → Box → Prop}

/-- The sector immediately following the center starts a triangle. -/
theorem firstSlice (a : Atlas (hex s) ps [c]) (g : Fans ps c f) (l : v∈c.nodes) :
    ∃p q,Follows v (f v) p ∧ Slice ps f v p q := by
  obtain ⟨i,t⟩ := g v l
  obtain ⟨p,m,x⟩ := leaves a l i t
  obtain ⟨q,n,y⟩ := leaves a l m (endsOf x).2.1
  have h : q≠f v := by
    intro h;subst q
    exact unpaired a.toDivision i m x y (nodeStop a l)
  exact ⟨_,_,x,m,n,Ne.symm x.1,h,y⟩

theorem uniform (a : Atlas (hex s) ps [c]) (g : Fans ps c f) (l : v∈c.nodes)
    (u : Glued ps c f F) (x : Follows v (f v) p) (b0 : Slice ps f v p q)
    (b1 : Slice ps f v b d) : F v b d ↔ F v p q := by
  obtain ⟨i,r⟩ := g v l
  let P (j : Box) := ∀z,Slice ps f v j z → (F v j z ↔ F v p q)
  have base : P (f v) := by
    intro z t
    exact (t.2.2.1 rfl).elim
  have move (j k : Box) (m : j∈ps) (n : k∈ps) (y : Follows v j k) (ih : P j) : P k := by
    intro z w
    by_cases t : j=f v
    · subst j
      have h := singleNext a.toDivision i n b0.1 y x
      subst k
      have := singleNext a.toDivision b0.1 w.2.1 b0.2.1 w.2.2.2.2 b0.2.2.2.2
      subst z
      exact Iff.rfl
    have j0 : Slice ps f v j k := ⟨m,n,t,w.2.2.1,y⟩
    have eq := u _ l _ l (f v) k k z j k w j0 (.inl ⟨rfl,rfl⟩) (.inr (.inr ⟨rfl,rfl⟩))
    exact eq.trans (ih k j0)
  have walk {j} (t : Around ps v (f v) j) : P j := by
    induction t with
    | start => exact base
    | more _ m n h ih => exact move _ _ m n h ih
  exact walk (orbit a l i b1.1 r (endsOf b1.2.2.2.2).1) _ b1

def Painted (ps : List Box) (f : V → Box) (F : V → Box → Box → Prop) (v : V) :=
  ∀p q,Slice ps f v p q → F v p q

theorem painted (a : Atlas (hex s) ps [c]) (g : Fans ps c f) (l : v∈c.nodes)
    (u : Glued ps c f F) (x : Slice ps f v b d) :
    Painted ps f F v ↔ F v b d := by
  refine ⟨fun h => h _ _ x,?_⟩
  intro h p q y
  obtain ⟨_,_,z,t⟩ := firstSlice a g l
  exact (uniform a g l u z t y).mpr ((uniform a g l u z t x).mp h)

theorem acrossTilePair (a : Atlas (hex s) ps [c]) (g : Fans ps c f)
    (l : v∈c.nodes) (j : w∈c.nodes) (u : Glued ps c f F)
    (m : p∈ps) (n : q∈ps) (x : Follows v p q) (y : Follows w q p) :
    Painted ps f F v ↔ Painted ps f F w := by
  obtain ⟨b,d,t,r⟩ := fromWing (f:=f) a l m n (.inl x)
  obtain ⟨h,i,z,w'⟩ := fromWing (f:=f) a j n m (.inl y)
  rw [painted a g l u t,painted a g j u z]
  exact u _ l _ j _ _ _ _ _ _ t z r w'

theorem crossing (a : Atlas (hex s) ps [c]) (g : Fans ps c f)
    (l : v∈c.nodes) (j : w∈c.nodes) (u : Glued ps c f F) (x : c.adj v w) :
    Painted ps f F v ↔ Painted ps f F w := by
  obtain ⟨_,e,t,h⟩ := x
  obtain ⟨p,m,q,n,b,y⟩ := label a t
  have k : Follows e.a p q := ⟨b,_,y⟩
  have z : Follows e.b q p := ⟨Ne.symm b,_,oppositeEnd a m n t y⟩
  rcases h with ⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩
  · exact acrossTilePair a g l j u m n k z
  exact acrossTilePair a g l j u n m z k

/-- Even after the exterior is removed, the internal triangular faces
form one connected family under adjacency along whole edges. -/
theorem triangleConnected (a : Atlas (hex s) ps [c]) (g : Fans ps c f)
    (u : Glued ps c f F) (l : v∈c.nodes) (j : w∈c.nodes)
    (x : Slice ps f v p q) (y : Slice ps f w b d) :
    F v p q ↔ F w b d := by
  rw [←painted a g l u x,←painted a g j u y]
  have step {v w} (i : v∈c.nodes) (r : w∈c.nodes) (h : Painted ps f F v) :
      Painted ps f F w := by
    apply Classical.byContradiction
    intro b
    obtain ⟨_,m,_,n,t,e,d⟩ := (a.placed _ List.mem_cons_self).conn
      (Painted ps f F) ⟨_,i,h⟩ ⟨_,r,b⟩
    exact e ((crossing a g m n u d).mp t)
  exact ⟨step l j,step j l⟩
end Fan70

/- 7. Scores -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45
open Weave Dual69
open Face70
namespace Fan70
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps : List Box} {p q h b d : Box} {v w : V}
variable {c : Graph} {f : V → Box}

abbrev Edges := Box → Box → Prop
abbrev Pieces := V → Box → Box → Prop
noncomputable def size (ps : List Box) (E : Edges) :=
  tot ps (fun p => tot ps (fun q => tag (E p q)))
noncomputable def amount (ps : List Box) (c : Graph) (T : Pieces) :=
  tot c.nodes (fun v => size ps (T v))
def cut (E : Edges) (p q : Box) : Edges :=
  fun b d => E b d ∧ ¬((b=p ∧ d=q) ∨ (b=q ∧ d=p))
def pop (T : Pieces) (v : V) (p q : Box) : Pieces :=
  fun w b d => T w b d ∧ ¬(w=v ∧ b=p ∧ d=q)
variable {T : Pieces} {E : Edges}

theorem eachPair (ps : List Box) (z : ps.Nodup) (m : p∈ps) (n : q∈ps) :
    tot ps (fun b => tot ps (fun d => tag (p=b ∧ q=d)))=1 := by
  have h (b : Box) : tot ps (fun d => tag (p=b ∧ q=d))=tag (p=b) := by
    by_cases t : p=b
    · simp only [t,true_and]
      rw [Net45.delta z,yes n,yes trivial]
    simp only [t,false_and,no not_false,zeroTot]
  rw [changeTot (fun b _ => h b),Net45.delta z,yes m]

theorem decrease (z : ps.Nodup) (m : p∈ps) (n : q∈ps)
    (h : p≠q) (x : E p q) (y : E q p) :
    size ps E=size ps (cut E p q)+2 := by
  have row (b : Box) (d : Box) :
      tag (E b d)=tag (cut E p q b d)+tag (p=b ∧ q=d)+tag (q=b ∧ p=d) := by
    unfold cut tag
    split <;> split <;> split <;> split <;> grind
  have step (b : Box) : tot ps (fun d => tag (E b d)) =
      tot ps (fun d => tag (cut E p q b d))+tot ps (fun d => tag (p=b ∧ q=d))+
      tot ps (fun d => tag (q=b ∧ p=d)) := by
    rw [changeTot (fun d _ => row b d),addTot,addTot]
  rw [size,changeTot (fun b _ => step b),addTot,addTot,eachPair ps z m n,eachPair ps z n m,size]
  omega

theorem reduceOne (a : Atlas (hex s) ps [c]) (l : v∈c.nodes) (m : p∈ps) (n : q∈ps)
    (u : T v p q) : amount ps c T=amount ps c (pop T v p q)+1 := by
  have row (w : V) : size ps (T w)=size ps (pop T v p q w)+tag (v=w) := by
    by_cases y : v=w
    · subst w
      have cell (b d : Box) :
          tag (T v b d)=tag (pop T v p q v b d)+tag (p=b ∧ q=d) := by
        unfold pop tag;split <;> split <;> split <;> grind
      have step (b : Box) : tot ps (fun d => tag (T v b d)) =
          tot ps (fun d => tag (pop T v p q v b d))+tot ps (fun d => tag (p=b ∧ q=d)) := by
        rw [changeTot (fun d _ => cell b d),addTot]
      rw [size,changeTot (fun b _ => step b),addTot,eachPair ps a.toDivision.nodup m n,yes rfl,size]
    have t : pop T v p q w = T w := by funext b d;simp [pop,Ne.symm y]
    rw [t,no y,Int.add_zero]
  rw [amount,changeTot (fun w _ => row w),addTot,Net45.delta (a.placed _ List.mem_cons_self).nv,yes l,amount]

theorem nonnegative (ps : List Box) (c : Graph) (T : Pieces) : 0≤amount ps c T := by
  rw [←zeroTot c.nodes]
  apply minTot;intro v _
  rw [←zeroTot ps]
  apply minTot;intro p _
  rw [←zeroTot ps]
  apply minTot;intro q _
  exact (boundsTag _).1

theorem noneLive (h : ¬∃v∈c.nodes,∃p∈ps,∃q∈ps,T v p q) : amount ps c T=0 := by
  rw [amount,←zeroTot c.nodes]
  apply changeTot;intro v l
  rw [size,←zeroTot ps]
  apply changeTot;intro p m
  rw [←zeroTot ps]
  apply changeTot;intro q n
  exact no (fun u => h ⟨_,l,_,m,_,n,u⟩)
end Fan70

/- 8. Free -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45
open Weave Dual69
open Face70
namespace Fan70
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps : List Box} {p q h b d : Box} {v w : V}
variable {c : Graph} {f : V → Box}

variable {T : Pieces} {E : Edges}

def Inside (ps : List Box) (c : Graph) (f : V → Box) (T : Pieces) :=
  ∀v∈c.nodes,∀p q,T v p q → Slice ps f v p q

def Runs (c : Graph) (f : V → Box) (T : Pieces) (p q : Box) :=
  ∃v∈c.nodes,∃b d,T v b d ∧ Uses f v b d p q

theorem corners (g : Fans ps c f) (i : v∈c.nodes)
    (t : Slice ps f v b d) (l : Uses f v b d p q) : p∈ps ∧ q∈ps := by
  have k := (g v i).1
  obtain ⟨m,n,_⟩ := t
  unfold Uses at l
  grind

theorem exterior (j : 7≤k) (z : Dissection s k ps) :
    ∃p∈ps,∃q∈ps,Next s p q := by
  obtain ⟨v,_,_,_,⟨l,d,h⟩,_⟩ := Rim69.fourTips j z
  obtain ⟨p,m,q,n,b,x⟩ := twoSides (inputGrid (Join20.equalOfPerfect z)).1 h
  exact ⟨_,m,_,n,b,v,d,l,x⟩

theorem reverseUsed (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps)
    (y : Next s p q) : ∃v∈c.nodes,∃b d,Slice ps f v b d ∧ Uses f v b d q p := by
  have b : Neighbors p q := by obtain ⟨h,w,j,_,t⟩ := y;exact ⟨h,w,j,t⟩
  obtain ⟨r,x⟩ := claimOf (f:=f) a n m (.inl b.symm)
  rcases r with _|⟨v,h,j⟩
  · exact (oppositeClaims (t:=none) a m n y x rfl).elim
  exact ⟨_,x.1,_,_,x.2⟩

/-- Any nonempty collection of triangles has a side contained in
exactly one member. This also applies after arbitrary deletions. -/
theorem opening (j : 7≤k) (z : Dissection s k ps)
    (a : Atlas (hex s) ps [c]) (g : Fans ps c f)
    (h : Inside ps c f T) (l : v∈c.nodes) (b : T v p q) :
    ∃x y,Runs c f T x y ∧ ¬Runs c f T y x := by
  apply Classical.byContradiction
  intro noneFree
  have transfer (v w : V) (i : v∈c.nodes) (r : w∈c.nodes) (x y p q b d : Box)
      (s1 : Slice ps f v p q) (s2 : Slice ps f w b d)
      (u : Uses f v p q x y) (t : Uses f w b d y x) (e : T v p q) : T w b d := by
    have back : Runs c f T y x := Classical.byContradiction
      (fun no => noneFree ⟨x,y,⟨v,i,p,q,e,u⟩,no⟩)
    obtain ⟨o,k,j,l,a1,a2⟩ := back
    obtain ⟨m,n⟩ := corners g i s1 u
    have eq := uniqueClaim (t:=some (w,b,d)) (u:=some (o,j,l)) a g n m
      ⟨r,s2,t⟩ ⟨k,h _ k _ _ a1,a2⟩
    simp only [Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact a1
  have glued : Glued ps c f T := by
    intro v i w r x y p q b d s1 s2 u t
    exact ⟨transfer v w i r x y p q b d s1 s2 u t,transfer w v r i y x b d p q s2 s1 t u⟩
  obtain ⟨x,m,y,n,r⟩ := exterior j z
  obtain ⟨w,i,b0,d,s0,u⟩ := reverseUsed (f:=f) a m n r
  have u0 := (triangleConnected a g glued l i (h _ l _ _ b) s0).mp b
  apply noneFree
  refine ⟨y,x,⟨w,i,b0,d,u0,u⟩,?_⟩
  rintro ⟨w',i',b',d',u',t'⟩
  exact notOuter a m n i' (wingOf a g i' (h _ i' _ _ u') t') r
end Fan70

/- 9. Shell -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45
open Weave Dual69
open Face70
namespace Fan70
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps : List Box} {p q h b d : Box} {v w : V}
variable {c : Graph} {f : V → Box}

variable {T : Pieces} {E : Edges}

def Corner (ps : List Box) (c : Graph) (f : V → Box) (H : Edges) :=
  ∀v∈c.nodes,∀b d,Slice ps f v b d →
    (H (f v) b ↔ H (f v) d) ∧ (H b d ↔ H b (f v)) ∧ (H d (f v) ↔ H d b)

def Balanced (ps : List Box) (E H : Edges) :=
  ∀p∈ps,∀q∈ps,E p q → (H p q ↔ H q p)

structure Shell (ps : List Box) (c : Graph) (f : V → Box) (T : Pieces) (E : Edges) : Prop where
  inside : Inside ps c f T
  sub : ∀p∈ps,∀q∈ps,E p q → Adj c f p q
  sym : ∀p∈ps,∀q∈ps,E p q → E q p
  guard : ∀p q,Runs c f T p q → E p q
  restore : ∀H,Corner ps c f H → Balanced ps E H → Balanced ps (Adj c f) H

theorem initial (a : Atlas (hex s) ps [c]) (g : Fans ps c f) :
    Shell ps c f (Slice ps f) (Adj c f) := by
  refine ⟨fun _ _ _ _ z => z,fun _ _ _ _ h => h,fun _ _ _ _ h => h.flip,?_,fun _ _ h => h⟩
  rintro p q ⟨v,l,b,d,x,t⟩
  exact claimAdj (t:=some (v,b,d)) a g ⟨l,x,t⟩

theorem repair (g : Fans ps c f) (s0 : Shell ps c f T E)
    (x : Runs c f T p q) {H : Edges} (r : Corner ps c f H)
    (t : Balanced ps (cut E p q) H) : Balanced ps E H := by
  obtain ⟨v,i,b,d,y,z⟩ := x
  have h := s0.inside _ i _ _ y
  obtain ⟨e1,e2,e3⟩ := r _ i _ _ h
  have l := (g v i).1
  have k1 := s0.guard (f v) b ⟨v,i,b,d,y,.inl ⟨rfl,rfl⟩⟩
  have k2 := s0.guard b d ⟨v,i,b,d,y,.inr (.inl ⟨rfl,rfl⟩)⟩
  have k3 := s0.guard d (f v) ⟨v,i,b,d,y,.inr (.inr ⟨rfl,rfl⟩)⟩
  obtain ⟨m,n,b0,d0,t0⟩ := h
  have u := t0.1
  have same : H p q ↔ H q p := by
    rcases z with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;> subst p <;> subst q
    · have a2 := t _ m _ n ⟨k2,by grind⟩
      have a3 := t _ n _ l ⟨k3,by grind⟩
      grind
    · have a1 := t _ l _ m ⟨k1,by grind⟩
      have a3 := t _ n _ l ⟨k3,by grind⟩
      grind
    have a1 := t _ l _ m ⟨k1,by grind⟩
    have a2 := t _ m _ n ⟨k2,by grind⟩
    grind
  intro o j w k u
  by_cases e : (o=p ∧ w=q) ∨ (o=q ∧ w=p)
  · grind
  exact t _ j _ k ⟨u,e⟩

theorem remove (a : Atlas (hex s) ps [c]) (g : Fans ps c f) (s0 : Shell ps c f T E)
    (i : v∈c.nodes) (y : T v b d) (z : Uses f v b d p q)
    (no : ¬Runs c f T q p) : Shell ps c f (pop T v b d) (cut E p q) := by
  have x := s0.inside _ i _ _ y
  obtain ⟨m,n⟩ := corners g i x z
  refine ⟨fun _ j _ _ h => s0.inside _ j _ _ h.1,
    fun _ j _ k h => s0.sub _ j _ k h.1,
    fun _ j _ k h => ⟨s0.sym _ j _ k h.1,fun e => h.2 (Or.symm (e.imp And.symm And.symm))⟩,?_,?_⟩
  · rintro o u ⟨w,j,r,l,⟨t,ne⟩,h⟩
    refine ⟨s0.guard _ _ ⟨w,j,r,l,t,h⟩,?_⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · have eq := uniqueClaim (t:=some (w,r,l)) (u:=some (v,b,d)) a g m n
        ⟨j,s0.inside _ j _ _ t,h⟩ ⟨i,x,z⟩
      simp only [Option.some.injEq,Prod.mk.injEq] at eq
      exact ne eq
    exact no ⟨w,j,r,l,t,h⟩
  intro H r t
  exact s0.restore _ r (repair g s0 ⟨_,i,_,_,y,z⟩ r t)
end Fan70

/- 10. Strip -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45
open Weave Dual69
open Face70
namespace Fan70
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps : List Box} {p q h b d : Box} {v w : V}
variable {c : Graph} {f : V → Box}

variable {T : Pieces} {E : Edges}

def Reduced (ps : List Box) (c : Graph) (f : V → Box) (E : Edges) :=
  ∀p∈ps,∀q∈ps,E p q → Adj c f p q

structure Spine (ps : List Box) (c : Graph) (f : V → Box) (E : Edges) : Prop where
  sub : Reduced ps c f E
  sym : ∀p∈ps,∀q∈ps,E p q → E q p
  restore : ∀H,Corner ps c f H → Balanced ps E H → Balanced ps (Adj c f) H
  count : size ps E=2*((ps.length:Int)-1)

theorem reduceAux (j : 7≤k) (z : Dissection s k ps)
    (a : Atlas (hex s) ps [c]) (g : Fans ps c f) (n : Nat) :
    ∀{T E}, Shell ps c f T E → amount ps c T≤(n:Int) →
    size ps E=2*((ps.length:Int)-1)+2*amount ps c T → ∃R,Spine ps c f R := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T E h l r
    by_cases any : ∃v∈c.nodes,∃p∈ps,∃q∈ps,T v p q
    · obtain ⟨v,i,p,_,q,_,t⟩ := any
      obtain ⟨x,y,⟨w,b,o,u,r1,h1⟩,no⟩ := opening j z a g h.inside i t
      have tri := h.inside _ b _ _ r1
      obtain ⟨m,n0⟩ := corners g b tri h1
      have pos := h.guard x y ⟨_,b,_,_,r1,h1⟩
      have D := decrease a.toDivision.nodup m n0 (h.sub _ m _ n0 pos).distinct pos (h.sym _ m _ n0 pos)
      have C := reduceOne a b tri.1 tri.2.1 r1
      have N := nonnegative ps c (pop T w o u)
      have h2 := remove a g h b r1 h1 no
      exact ih (n-1) (by omega) h2 (by omega) (by omega)
    have := noneLive any
    exact ⟨E,h.sub,h.sym,h.restore,by omega⟩

/-- Remove a free edge with each triangle. At the end, exactly k-1
undirected edges carry all the original corner constraints. -/
theorem spine (j : 7≤k) (z : Dissection s k ps) (a : Atlas (hex s) ps [c])
    (g : Fans ps c f) : ∃R,Spine ps c f R := by
  apply reduceAux j z a g (amount ps c (Slice ps f)).toNat (initial a g)
  · omega
  have u := euler z a g
  change 2*(ps.length:Int)-size ps (Adj c f)+2*amount ps c (Slice ps f)=2 at u
  omega
end Fan70

/- 11. Spread -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45
open Weave Dual69
open Face70
namespace Fan70
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps : List Box} {p q h b d : Box} {v w : V}
variable {c : Graph} {f : V → Box}

variable {H E : Edges}

theorem agreeSide (a : Atlas (hex s) ps [c]) (g : Fans ps c f)
    (u : Corner ps c f H) (r : Balanced ps (Adj c f) H)
    (l : v∈c.nodes) (y : Slice ps f v b d) (x : Uses f v b d p q) :
    H p q ↔ H b d := by
  obtain ⟨h1,h2,h3⟩ := u _ l _ _ y
  have l1 := claimAdj (t:=some (v,b,d)) (p:=f v) (q:=b) a g ⟨l,y,.inl ⟨rfl,rfl⟩⟩
  have l2 := claimAdj (t:=some (v,b,d)) (p:=b) (q:=d) a g ⟨l,y,.inr (.inl ⟨rfl,rfl⟩)⟩
  have k1 := r _ (g v l).1 _ y.1 l1
  have k2 := r _ y.1 _ y.2.1 l2
  unfold Uses at x;grind

theorem triangleOf (a : Atlas (hex s) ps [c]) (g : Fans ps c f)
    (u : Corner ps c f H) (r : Balanced ps (Adj c f) H)
    (m : p∈ps) (n : q∈ps) (x : Adj c f p q) :
    ∃v∈c.nodes,∃b d,Slice ps f v b d ∧ (H p q ↔ H b d) := by
  obtain ⟨t,y⟩ := claimOf a m n x
  rcases t with _|⟨v,b,d⟩
  · obtain ⟨v,l,b,d,h,z⟩ := reverseUsed (f:=f) a m n y
    exact ⟨v,l,b,d,h,(r _ m _ n x).trans (agreeSide a g u r l h z)⟩
  exact ⟨v,y.1,b,d,y.2.1,agreeSide a g u r y.1 y.2.1 y.2.2⟩

theorem constantOnDarts (a : Atlas (hex s) ps [c]) (g : Fans ps c f)
    (u : Corner ps c f H) (r : Balanced ps (Adj c f) H)
    (m : p∈ps) (n : q∈ps) (x : Adj c f p q)
    (m' : b∈ps) (n' : d∈ps) (y : Adj c f b d) : H p q ↔ H b d := by
  have t : Glued ps c f (fun _ => H) := by
    intro v l w i o j b d h k t1 t2 f1 f2
    obtain ⟨o1,j1⟩ := corners g l t1 f1
    have e := r _ o1 _ j1 (claimAdj (t:=some (v,b,d)) a g ⟨l,t1,f1⟩)
    exact (agreeSide a g u r l t1 f1).symm.trans (e.trans (agreeSide a g u r i t2 f2))
  obtain ⟨v,l,j,o,t1,h1⟩ := triangleOf a g u r m n x
  obtain ⟨w,i,z,k,t2,h2⟩ := triangleOf a g u r m' n' y
  exact h1.trans ((triangleConnected a g t l i t1 t2).trans h2.symm)

theorem hasNeighbor (j : 7≤k) (z : Dissection s k ps)
    (a : Atlas (hex s) ps [c]) (f : V → Box) (m : p∈ps) : ∃q∈ps,Adj c f p q := by
  apply Classical.byContradiction;intro h
  have u (b : Box) (i : b∈ps) (d : Box) (l : d∈ps) (x : Adj c f b d) :
      b=p ↔ d=p := by
    constructor
    · intro e;subst b;exact (h ⟨_,l,x⟩).elim
    intro e;subst d;exact (h ⟨_,i,x.flip⟩).elim
  obtain ⟨b,i,d,l,t⟩ := exterior j z
  have e := (augLinked a f (fun x => x=p) u _ m _ i).mp rfl
  have e' := (augLinked a f (fun x => x=p) u _ m _ l).mp rfl
  exact t.1 (e.trans e'.symm)
end Fan70

/- 12. Port -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45
open Weave Dual69
open Face70
namespace Fan70
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps : List Box} {p q h b d : Box} {v w : V}
variable {c : Graph} {f : V → Box}

variable {E : Edges}
abbrev Point := Box × Bool
abbrev Paint := Box → Box → Point
def live (ps : List Box) (c : Graph) (f : V → Box) (P : Paint) (x : Point) :=
  ∃b∈ps,∃d∈ps,Adj c f b d ∧ P b d=x
def consistent (ps : List Box) (c : Graph) (f : V → Box) (P : Paint) :=
  ∀U : Point → Prop, Corner ps c f (fun b d => U (P b d))

def taken (E : Edges) (P : Paint) (xs : List Point) : Edges :=
  fun b d => E b d ∧ P b d∈xs ∧ P d b∈xs

theorem subsetLength {α : Type} {l r : List α} (u : l.Nodup) (h : l⊆r) : (l.length:Int)≤r.length := by
  have x : tot l (fun _ => 1) ≤ tot l (fun b => tot r (fun d => tag (d=b))) :=
    by apply minTot;intro x m;exact someTag (h m) rfl
  rw [oneTot,swapTot] at x
  refine Int.le_trans x ?_
  rw [←oneTot r]
  apply minTot;intro b _
  rw [Net45.delta u]
  exact (boundsTag _).2

theorem sizeMono {A B : Edges} (u : ∀p∈ps,∀q∈ps,A p q → B p q) : size ps A≤size ps B := by
  apply minTot;intro b m;apply minTot;intro d n
  have := u _ m _ n
  unfold tag;split <;> split <;> grind

theorem growSize (a : Atlas (hex s) ps [c]) (e : Spine ps c f E) {P : Paint}
    {l : List Point} (m : b∈ps) (n : d∈ps) (x : E b d) (i : P b d∈l) (j : P d b∉l) :
    size ps (taken E P l)+2 ≤ size ps (taken E P (P d b::l)) := by
  have x1 : taken E P (P d b::l) b d := ⟨x,List.mem_cons_of_mem _ i,List.mem_cons_self⟩
  have x2 : taken E P (P d b::l) d b := ⟨e.sym _ m _ n x,List.mem_cons_self,List.mem_cons_of_mem _ i⟩
  rw [decrease a.toDivision.nodup m n (e.sub _ m _ n x).distinct x1 x2]
  apply Int.add_le_add_right
  apply sizeMono
  intro p _ q _ h
  refine ⟨⟨h.1,List.mem_cons_of_mem _ h.2.1,List.mem_cons_of_mem _ h.2.2⟩,?_⟩
  rcases h with ⟨_,l1,l2⟩
  grind

theorem portBound (a : Atlas (hex s) ps [c]) (g : Fans ps c f)
    (e : Spine ps c f E) {P : Paint} (h : consistent ps c f P)
    {ys : List Point} (ny : ys.Nodup) (ok : ∀x∈ys,live ps c f P x) :
    ys.length ≤ ps.length := by
  have extend (l : List Point) (_i : l.Nodup) (seen : ∀x∈l,live ps c f P x)
      (b : 0<l.length) (small : l.length<ys.length) :
      ∃o∈ps,∃d∈ps,E o d ∧ P o d∈l ∧ P d o∉l := by
    apply Classical.byContradiction
    intro no
    have u : Balanced ps E (fun p q => P p q∈l) := by
      intro p m q n x
      constructor
      · intro f
        exact Classical.byContradiction (fun y => no ⟨p,m,q,n,x,f,y⟩)
      intro f
      exact Classical.byContradiction (fun y => no ⟨q,n,p,m,e.sym _ m _ n x,f,y⟩)
    have v := e.restore _ (h (fun t => t∈l)) u
    obtain ⟨r,m⟩ := List.exists_mem_of_ne_nil l (List.length_pos_iff.mp b)
    obtain ⟨p,m1,q,n1,x1,rfl⟩ := seen r m
    have sub : ys⊆l := by
      intro x y
      obtain ⟨o,m2,d,n2,x2,rfl⟩ := ok x y
      exact (constantOnDarts a g (h (fun t => t∈l)) v m1 n1 x1 m2 n2 x2).mp m
    have := subsetLength ny sub
    omega
  have grow (n : Nat) (small : n<ys.length) :
      ∃l : List Point, l.Nodup ∧ (∀x∈l,live ps c f P x) ∧ l.length=n+1 ∧
          2*(n:Int)≤size ps (taken E P l) := by
    induction n with
    | zero =>
      obtain ⟨r,m⟩ := List.exists_mem_of_ne_nil ys (List.length_pos_iff.mp small)
      refine ⟨[r],by simp,by simpa using ok r m,rfl,?_⟩
      simp only [Int.natCast_zero,Int.mul_zero]
      rw [←zeroTot ps]
      apply minTot;intro _ _
      rw [←zeroTot ps]
      apply minTot;intro _ _
      exact (boundsTag _).1
    | succ n ih =>
      obtain ⟨l,i,seen,b,w⟩ := ih (by omega)
      obtain ⟨o,m,d,t,x,r,s0⟩ := extend l i seen (by omega) (by omega)
      have y := growSize a e m t x r s0
      refine ⟨P d o::l,List.nodup_cons.mpr ⟨s0,i⟩,?_,by simp [b],by omega⟩
      intro z k
      rcases List.mem_cons.mp k with eq|k
      · exact ⟨d,t,o,m,(e.sub _ m _ t x).flip,eq.symm⟩
      exact seen z k
  by_cases k : ys.length=0
  · omega
  obtain ⟨l,_,_,_,u⟩ := grow (ys.length-1) (by omega)
  have r : size ps (taken E P l) ≤ size ps E := sizeMono fun _ _ _ _ h => h.1
  have := e.count
  omega
end Fan70

/- 13. Link -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45
open Weave Dual69
open Face70
namespace Fan70
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps : List Box} {p q h b d : Box} {v w : V}
variable {c : Graph} {f : V → Box}

/-- Ordered link of a tile. A step q to h at p is the triangular
corner from the dart (q,p) to the dart (p,h). -/
def Turn (ps : List Box) (c : Graph) (f : V → Box) (p q h : Box) :=
  ∃v∈c.nodes,∃b d,Slice ps f v b d ∧ Uses f v b d q p ∧ Uses f v b d p h

def together (ps : List Box) (c : Graph) (f : V → Box) (p : Box) :=
  ∀U : Box → Prop, (∀q h, Turn ps c f p q h → (U q ↔ U h)) →
    ∀q∈ps,∀h∈ps,Adj c f p q → Adj c f p h → (U q ↔ U h)

noncomputable def splitAt (p : Box) (U : Box → Prop) : Paint := by
  classical
  exact fun b d => (b,decide (b=p ∧ U d))

theorem splitConsistent {U : Box → Prop}
    (coh : ∀q h,Turn ps c f p q h → (U q ↔ U h)) :
    consistent ps c f (splitAt p U) := by
  intro F v i b d x
  have eq (o q h : Box) (u : Uses f v b d q o) (t : Uses f v b d o h) :
      splitAt p U o q=splitAt p U o h := by
    by_cases r : o=p
    · subst o; simp [splitAt,coh q h ⟨_,i,_,_,x,u,t⟩]
    simp [splitAt,r]
  have e1 := eq (f v) d b (.inr (.inr ⟨rfl,rfl⟩)) (.inl ⟨rfl,rfl⟩)
  have e2 := eq b (f v) d (.inl ⟨rfl,rfl⟩) (.inr (.inl ⟨rfl,rfl⟩))
  have e3 := eq d b (f v) (.inr (.inl ⟨rfl,rfl⟩)) (.inr (.inr ⟨rfl,rfl⟩))
  simp [e1,e2,e3]

theorem noPinch (j : 7≤k) (z : Dissection s k ps)
    (a : Atlas (hex s) ps [c]) (g : Fans ps c f) (m : p∈ps)
    {U : Box → Prop} (coh : ∀q h,Turn ps c f p q h → (U q ↔ U h))
    (n : q∈ps) (l : h∈ps) (x : Adj c f p q) (y : Adj c f p h) (b : U q) : U h := by
  apply Classical.byContradiction
  intro no
  let ys : List Point := (p,true)::ps.map (fun r => (r,false))
  have nd : ys.Nodup := by
    simp only [ys,List.nodup_cons]
    refine ⟨?_,?_⟩
    · simp
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h e => h (congrArg Prod.fst e)) a.toDivision.nodup
  have ok : ∀t∈ys,live ps c f (splitAt p U) t := by
    intro t u
    rcases List.mem_cons.mp u with rfl|u
    · exact ⟨p,m,q,n,x,by simp [splitAt,b]⟩
    obtain ⟨r,i,rfl⟩ := List.mem_map.mp u
    by_cases e : r=p
    · subst r; exact ⟨p,m,h,l,y,by simp [splitAt,no]⟩
    obtain ⟨d,w,t⟩ := hasNeighbor j z a f i
    exact ⟨r,i,d,w,t,by simp [splitAt,e]⟩
  obtain ⟨_,e⟩ := spine j z a g
  have h0 := portBound a g e (splitConsistent coh) nd ok
  simp [ys] at h0
  omega

/-- Every link in the triangulation is connected, including at the
boundary. The argument permits an arbitrary incident center per face. -/
theorem linkConnected (j : 7≤k) (z : Dissection s k ps)
    (a : Atlas (hex s) ps [c]) (g : Fans ps c f) (m : p∈ps) : together ps c f p := by
  intro U h _ i _ l x y
  exact ⟨noPinch j z a g m h i l x y,noPinch j z a g m h l i y x⟩
end Fan70

/- 14. Spin -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45
open Weave Dual69
open Face70
namespace Fan70
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps : List Box} {p q h b d : Box} {v w : V}
variable {c : Graph} {f : V → Box}

/-- Closing a boundary link by its unique exterior corner. -/
def Ring (s : Int) (ps : List Box) (c : Graph) (f : V → Box) (p q h : Box) :=
  Turn ps c f p q h ∨ (Next s q p ∧ Next s p h)

def JoinAt (s : Int) (ps : List Box) (c : Graph) (f : V → Box) (p q h : Box) :=
  ∃t,Claim s ps c f q p t ∧ Claim s ps c f p h t

theorem joinRing : JoinAt s ps c f p q h ↔ Ring s ps c f p q h := by
  constructor
  · rintro ⟨_|⟨v,b,d⟩,x,y⟩
    · exact .inr ⟨x,y⟩
    exact .inl ⟨v,x.1,b,d,x.2.1,x.2.2,y.2.2⟩
  rintro (⟨v,i,b,d,u,x,y⟩|⟨x,y⟩)
  · exact ⟨some (v,b,d),⟨i,u,x⟩,⟨i,u,y⟩⟩
  exact ⟨none,x,y⟩

variable {t : Region}

theorem march (g : Fans ps c f) (y : Cycle s ps) (m : p∈ps) (n : q∈ps)
    (x : Claim s ps c f q p t) : ∃h∈ps,Claim s ps c f p h t := by
  rcases t with _|⟨v,b,d⟩
  · exact y.leave _ m (y.links _ n _ m x).2.1
  obtain ⟨i,z,l⟩ := x
  rcases l with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩ <;> subst p
  · exact ⟨d,z.2.1,i,z,.inr (.inl ⟨rfl,rfl⟩)⟩
  · exact ⟨_,(g _ i).1,i,z,.inr (.inr ⟨rfl,rfl⟩)⟩
  exact ⟨b,z.1,i,z,.inl ⟨rfl,rfl⟩⟩

theorem retreat (g : Fans ps c f) (y : Cycle s ps) (m : p∈ps) (n : q∈ps)
    (x : Claim s ps c f p q t) : ∃h∈ps,Claim s ps c f h p t := by
  rcases t with _|⟨v,b,d⟩
  · exact y.arrive _ m (y.links _ m _ n x).1
  obtain ⟨i,z,l⟩ := x
  rcases l with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> subst p
  · exact ⟨d,z.2.1,i,z,.inr (.inr ⟨rfl,rfl⟩)⟩
  · exact ⟨_,(g _ i).1,i,z,.inl ⟨rfl,rfl⟩⟩
  exact ⟨b,z.1,i,z,.inr (.inl ⟨rfl,rfl⟩)⟩

theorem firstUnique (y : Cycle s ps) (m : p∈ps) (n : q∈ps) (k : h∈ps)
    (x : Claim s ps c f p q t) (z : Claim s ps c f p h t) : q=h := by
  rcases t with _|⟨v,b,d⟩
  · exact y.forwards _ m _ n _ k x z
  have u := x.2.2
  have r := z.2.2
  obtain ⟨_,_,l,i,e,_⟩ := x.2.1
  unfold Uses at u r;grind

theorem lastUnique (y : Cycle s ps) (m : p∈ps) (n : q∈ps) (k : h∈ps)
    (x : Claim s ps c f q p t) (z : Claim s ps c f h p t) : q=h := by
  rcases t with _|⟨v,b,d⟩
  · exact y.backwards _ m _ n _ k x z
  have u := x.2.2
  have r := z.2.2
  obtain ⟨_,_,l,i,e,_⟩ := x.2.1
  unfold Uses at u r;grind

theorem spinOut (a : Atlas (hex s) ps [c]) (g : Fans ps c f) (y : Cycle s ps)
    (m : p∈ps) (n : q∈ps) (i : h∈ps) (j : d∈ps)
    (x : Ring s ps c f p q h) (z : Ring s ps c f p q d) : h=d := by
  obtain ⟨t,u,b⟩ := joinRing.mpr x
  obtain ⟨r,v,k⟩ := joinRing.mpr z
  have := uniqueClaim a g n m u v
  subst r
  exact firstUnique y m i j b k

theorem spinIn (a : Atlas (hex s) ps [c]) (g : Fans ps c f) (y : Cycle s ps)
    (m : p∈ps) (n : q∈ps) (i : h∈ps) (j : d∈ps)
    (x : Ring s ps c f p h q) (z : Ring s ps c f p d q) : h=d := by
  obtain ⟨t,u,b⟩ := joinRing.mpr x
  obtain ⟨r,v,k⟩ := joinRing.mpr z
  have := uniqueClaim a g m n b k
  subst r
  exact lastUnique y m i j u v

theorem outIff (a : Atlas (hex s) ps [c]) (g : Fans ps c f) (y : Cycle s ps)
    (m : p∈ps) (n : q∈ps) : Adj c f p q ↔ ∃h∈ps,Ring s ps c f p q h := by
  constructor
  · intro u
    obtain ⟨_,b⟩ := claimOf a n m u.flip
    obtain ⟨_,i,t⟩ := march g y m n b
    exact ⟨_,i,joinRing.mp ⟨_,b,t⟩⟩
  rintro ⟨_,_,u⟩
  obtain ⟨_,b,_⟩ := joinRing.mpr u
  exact (claimAdj a g b).flip

theorem inIff (a : Atlas (hex s) ps [c]) (g : Fans ps c f) (y : Cycle s ps)
    (m : p∈ps) (n : q∈ps) : Adj c f p q ↔ ∃h∈ps,Ring s ps c f p h q := by
  constructor
  · intro u
    obtain ⟨_,b⟩ := claimOf a m n u
    obtain ⟨_,i,t⟩ := retreat g y m n b
    exact ⟨_,i,joinRing.mp ⟨_,t,b⟩⟩
  rintro ⟨_,_,u⟩
  obtain ⟨_,_,b⟩ := joinRing.mpr u
  exact claimAdj a g b
end Fan70

/- 15. LinkPath -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45
open Weave Dual69
open Face70
namespace Fan70
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps : List Box} {p q h b d : Box} {v w : V}
variable {c : Graph} {f : V → Box}

theorem invariant (a : Atlas (hex s) ps [c]) (g : Fans ps c f)
    (y : Cycle s ps) (m : p∈ps) (F : Box → Prop)
    (step : ∀i∈ps,∀j∈ps,Ring s ps c f p i j → F i → F j)
    (n : q∈ps) (l : h∈ps) (t : Ring s ps c f p q h) : F q ↔ F h := by
  refine ⟨step _ n _ l t,?_⟩
  intro e
  apply Classical.byContradiction;intro no
  let R := Ring s ps c f p
  have d := a.toDivision.nodup
  have out (i : Box) (r : i∈ps) :
      tot ps (fun j => tag (R i j ∧ F i))=tag (Adj c f p i ∧ F i) := by
    rw [once d _ (fun _ j _ k u v => spinOut a g y m r j k u.1 v.1)]
    apply congrArg tag;apply propext
    rw [outIff a g y m r]
    unfold R;grind
  have into (i : Box) (r : i∈ps) :
      tot ps (fun j => tag (R j i ∧ F i))=tag (Adj c f p i ∧ F i) := by
    rw [once d _ (fun _ j _ k u v => spinIn a g y m r j k u.1 v.1)]
    apply congrArg tag;apply propext
    rw [inIff a g y m r]
    unfold R;grind
  have D (i : Box) (u : i∈ps) (j : Box) (v : j∈ps) :
      tag (R i j ∧ F i)+tag (q=i ∧ h=j)≤tag (R i j ∧ F j) := by
    have := step i u j v
    unfold R tag;split <;> split <;> split <;> grind
  have w : tot ps (fun i => tot ps (fun j => tag (R i j ∧ F i)+tag (q=i ∧ h=j))) ≤
      tot ps (fun i => tot ps (fun j => tag (R i j ∧ F j))) :=
    minTot (fun i u => minTot (D i u))
  have row (i : Box) (r : i∈ps) :
      tot ps (fun j => tag (R i j ∧ F i)+tag (q=i ∧ h=j))=
      tag (Adj c f p i ∧ F i)+tot ps (fun j => tag (q=i ∧ h=j)) := by
    rw [addTot,out i r]
  rw [changeTot row,addTot,eachPair ps d n l,swapTot ps ps (fun i j => tag (R i j ∧ F j)),
      changeTot into] at w
  omega

inductive Along (ps : List Box) (c : Graph) (f : V → Box) (p q : Box) : Box → Prop
  | start : Along ps c f p q q
  | more {b d} : Along ps c f p q b → Turn ps c f p b d → Along ps c f p q d

/-- At an inner tile, start anywhere. At a boundary tile, start
immediately after the exterior corner. Only triangular steps are used. -/
theorem walkAll (j : 7≤k) (z : Dissection s k ps)
    (a : Atlas (hex s) ps [c]) (g : Fans ps c f) (y : Cycle s ps)
    (m : p∈ps) (n : q∈ps) (l : h∈ps)
    (x : Adj c f p q) (r : Adj c f p h) (start : ¬Outer s p ∨ Next s p q) :
    Along ps c f p q h := by
  let U := Along ps c f p q
  have step (b : Box) (i : b∈ps) (d : Box) (v : d∈ps)
      (e : Ring s ps c f p b d) (t : U b) : U d := by
    rcases e with e|⟨_,e⟩
    · exact Along.more t e
    rcases start with u|u
    · exact (u (y.links _ m _ v e).1).elim
    have := y.forwards _ m _ n _ v u e
    subst d
    exact Along.start
  have coh (b d : Box) (u : Turn ps c f p b d) : U b ↔ U d := by
    obtain ⟨_,i,_,_,t,w,v⟩ := u
    exact invariant a g y m U step (corners g i t w).1 (corners g i t v).2
      (.inl ⟨_,i,_,_,t,w,v⟩)
  exact (linkConnected j z a g m U coh _ n _ l x r).mp Along.start

theorem exit (a : Atlas (hex s) ps [c]) (g : Fans ps c f)
    (m : p∈ps) (n : q∈ps) (x : Next s q p) : ¬∃h,Turn ps c f p q h := by
  rintro ⟨_,_,i,_,_,t,w,_⟩
  exact notOuter a n m i (wingOf a g i t w) x

theorem entry (a : Atlas (hex s) ps [c]) (g : Fans ps c f)
    (m : p∈ps) (n : q∈ps) (x : Next s p q) : ¬∃h,Turn ps c f p h q := by
  rintro ⟨_,_,i,_,_,t,_,w⟩
  exact notOuter a m n i (wingOf a g i t w) x
end Fan70

/- 16. NoBack -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45
open Weave Dual69
open Face70
namespace Fan70
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps : List Box} {p q h b d : Box} {v w : V}
variable {c : Graph} {f : V → Box}

/-- Two triangular faces cannot be opposite copies of the same triple.
They would form a nonempty subcollection with no free edge. -/
theorem notCopies (j : 7≤k) (z : Dissection s k ps)
    (a : Atlas (hex s) ps [c]) (g : Fans ps c f) {r t : Box}
    (i : v∈c.nodes) (l : w∈c.nodes) (x : Slice ps f v b d) (y : Slice ps f w r t)
    (same : ∀p q, Uses f v b d p q ↔ Uses f w r t q p) : False := by
  let T : Pieces := fun u o m => (u=v ∧ o=b ∧ m=d) ∨ (u=w ∧ o=r ∧ m=t)
  have inside : Inside ps c f T := by
    intro u _ o m h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> assumption
  obtain ⟨p,q,⟨u,_,o,m,e,k⟩,no⟩ := opening j z a g inside i (p:=b) (q:=d) (.inl ⟨rfl,rfl,rfl⟩)
  apply no
  rcases e with ⟨u1,u2,u3⟩|⟨u1,u2,u3⟩ <;> subst u <;> subst o <;> subst m
  · exact ⟨w,l,r,t,.inr ⟨rfl,rfl,rfl⟩,(same _ _).mp k⟩
  exact ⟨v,i,b,d,.inl ⟨rfl,rfl,rfl⟩,(same _ _).mpr k⟩

theorem third (x : Slice ps f v b d) (u : Uses f v b d q p) (t : Uses f v b d p h)
    (r o : Box) :
    Uses f v b d r o ↔ (r=q ∧ o=p) ∨ (r=p ∧ o=h) ∨ (r=h ∧ o=q) := by
  obtain ⟨_,_,b0,d0,k,_⟩ := x
  unfold Uses at u t ⊢
  grind

theorem noDouble (j : 7≤k) (z : Dissection s k ps)
    (a : Atlas (hex s) ps [c]) (g : Fans ps c f)
    (x : Turn ps c f p q h) (y : Turn ps c f p h q) : False := by
  obtain ⟨v,i,b,d,t,u,k⟩ := x
  obtain ⟨w,l,r,s',t',u',k'⟩ := y
  apply notCopies j z a g i l t t'
  intro r o
  rw [third t u k,third t' u' k']
  grind

def OnTriangle (f : V → Box) (v : V) (b d p : Box) := p=f v ∨ p=b ∨ p=d

theorem oriented (t : Slice ps f v b d) (u : OnTriangle f v b d p)
    (x : OnTriangle f v b d q) (l : p≠q) : Uses f v b d p q ∨ Uses f v b d q p := by
  obtain ⟨_,_,_,_,_,_⟩ := t
  unfold OnTriangle at u x
  unfold Uses
  grind

/-- The unordered three vertices determine a triangle, including its
junction label and the directed side that indexes it. -/
theorem noRepeat (j : 7≤k) (z : Dissection s k ps)
    (a : Atlas (hex s) ps [c]) (g : Fans ps c f) {r t : Box}
    (i : v∈c.nodes) (l : w∈c.nodes) (x : Slice ps f v b d) (y : Slice ps f w r t)
    (same : ∀p,OnTriangle f v b d p ↔ OnTriangle f w r t p) :
    v=w ∧ b=r ∧ d=t := by
  have edge {v w : V} {b d r t : Box} (i : v∈c.nodes) (l : w∈c.nodes)
      (x : Slice ps f v b d) (y : Slice ps f w r t)
      (same : ∀p,OnTriangle f v b d p ↔ OnTriangle f w r t p)
      (ne : ¬(v=w ∧ b=r ∧ d=t)) {p q : Box} (e : Uses f v b d p q) :
      Uses f w r t q p := by
    have k : OnTriangle f v b d p ∧ OnTriangle f v b d q := by
      unfold Uses at e
      unfold OnTriangle
      grind
    rcases oriented y ((same _).mp k.1) ((same _).mp k.2) (wingOf a g i x e).ne with h|h
    · obtain ⟨m,n⟩ := corners g i x e
      have eq := uniqueClaim (t:=some (v,b,d)) (u:=some (w,r,t)) a g m n ⟨i,x,e⟩ ⟨l,y,h⟩
      simp only [Option.some.injEq,Prod.mk.injEq] at eq
      exact (ne eq).elim
    exact h
  apply Classical.byContradiction
  intro ne
  exact notCopies j z a g i l x y (fun _ _ =>
    ⟨edge i l x y same ne,edge l i y x (fun p => (same p).symm) (by grind)⟩)

end Fan70

/- 17. Result -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45
open Weave Dual69
open Face70
namespace Fan70
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps : List Box} {p q h b d : Box} {v w : V}
variable {c : Graph} {f : V → Box}

/-- A link is described by triangular steps, and additionally by the
permutation obtained on adjoining the single possible exterior step. -/
structure Link (s : Int) (ps : List Box) (c : Graph) (f : V → Box) (p : Box) : Prop where
  connected : together ps c f p
  forward : ∀q∈ps,Adj c f p q ↔ ∃h∈ps,Ring s ps c f p q h
  backward : ∀q∈ps,Adj c f p q ↔ ∃h∈ps,Ring s ps c f p h q
  atMostOne : ∀q∈ps,∀h∈ps,∀b∈ps,Ring s ps c f p q h → Ring s ps c f p q b → h=b
  atMostOnePrev : ∀q∈ps,∀h∈ps,∀b∈ps,Ring s ps c f p h q → Ring s ps c f p b q → h=b
  simple : ∀q h,Turn ps c f p q h → Turn ps c f p h q → False
  internal : Core s p → ∀q∈ps,∀h∈ps,Adj c f p q → Adj c f p h → Along ps c f p q h
  boundary : Outer s p → ∃q∈ps,∃h∈ps,
    Next s p q ∧ Next s h p ∧ q≠h ∧ (¬∃b,Turn ps c f p b q) ∧
    (¬∃b,Turn ps c f p h b) ∧ ∀b∈ps,Adj c f p b → Along ps c f p q b

theorem links (j : 7≤k) (z : Dissection s k ps)
    (a : Atlas (hex s) ps [c]) (g : Fans ps c f) (y : Cycle s ps) (m : p∈ps) :
    Link s ps c f p := by
  refine ⟨linkConnected j z a g m, fun _ i => outIff a g y m i, fun _ i => inIff a g y m i,
    fun _ i _ h _ n => spinOut a g y m i h n,
    fun _ i _ h _ n => spinIn a g y m i h n,
    fun _ _ => noDouble j z a g,?_,?_⟩
  · intro u q n h i t x
    exact walkAll j z a g y m n i t x (.inl ((outsideIff z m).mpr u))
  intro u
  obtain ⟨q,n,t⟩ := y.leave _ m u
  obtain ⟨h,l,x⟩ := y.arrive _ m u
  have ne : q≠h := by
    intro e
    subst h
    exact oppositeClaims (f:=f) (t:=none) (u:=none) a m n t x rfl
  refine ⟨q,n,h,l,t,x,ne,entry a g m n t,exit a g m l x,?_⟩
  intro b i h
  exact walkAll j z a g y m n i (.inl (y.links _ m _ n t).2.2) h (.inr t)

/-- Explicit finite incidences and connectivity for a triangular
complex. This record contains no enumerator or metric coverage axiom. -/
structure Complex (s : Int) (k : Nat) (ps : List Box) (c : Graph) (f : V → Box) : Prop where
  input : Dual69.Data s k ps c f
  loops : ∀v∈c.nodes,Loop ps v
  polygons : ∀p∈ps,∀q∈ps,Neighbors p q → ∃t u,
    Face70.Dart s c p q t ∧ Face70.Dart s c q p u ∧ t≠u ∧
    (∀r,Face70.Dart s c p q r → r=t) ∧ (∀r,Face70.Dart s c q p r → r=u)
  cover : ∀p∈ps,∀q∈ps,
    Adj c f p q ↔ ∃t,Claim s ps c f p q t ∧ ∀u,Claim s ps c f p q u → u=t
  separation : ∀p∈ps,∀q∈ps,∀t u,Claim s ps c f p q t → Claim s ps c f q p u → t≠u
  distinct : ∀v∈c.nodes,∀w∈c.nodes,∀b d r t,
    Slice ps f v b d → Slice ps f w r t →
    (∀p,OnTriangle f v b d p ↔ OnTriangle f w r t p) → v=w ∧ b=r ∧ d=t
  localCount : ∀v∈c.nodes,volume ps f v=valence ps v-2
  total : amount ps c (Slice ps f)=2*k-c.r-2
  characteristic : 2*(ps.length:Int)-size ps (Adj c f)+2*amount ps c (Slice ps f)=2
  connected : ∀F,Glued ps c f F → ∀v∈c.nodes,∀w∈c.nodes,∀p q b d,
    Slice ps f v p q → Slice ps f w b d → (F v p q ↔ F w b d)
  free : ∀T,Inside ps c f T → ∀v∈c.nodes,∀p q,T v p q →
    ∃b d,Runs c f T b d ∧ ¬Runs c f T d b
  residual : ∃R,Spine ps c f R
  around : ∀p∈ps,Link s ps c f p

theorem complete (j : 7≤k) (z : Dissection s k ps)
    (data : Dual69.Data s k ps c f) : Complex s k ps c f := by
  have a := data.placed
  have g := data.centers
  refine ⟨data,fun _ i => loop a i,?_,fun _ i _ l => exactCover a g i l,
    fun _ m _ n _ _ => oppositeClaims a m n,fun _ i _ l _ _ _ _ => noRepeat j z a g i l,
    fun _ l => perJunction a g l,triangleCensus z a g,euler z a g,
    fun _ u _ i _ l _ _ _ _ => triangleConnected a g u i l,
    fun _ u _ i _ _ => opening j z a g u i,spine j z a g,
    fun _ m => links j z a g data.ring m⟩
  intro p m q n x
  obtain ⟨t,u,b,d,k⟩ := bothFaces a m n x
  exact ⟨t,u,b,d,k,fun _ h => unique a m n h b,fun _ h => unique a n m h d⟩

theorem extract (j : Floor69.Range k) (z : Dissection s k ps) :
    ∃c f,Complex s k ps c f := by
  obtain ⟨c,f,d⟩ := Dual69.extract j z
  exact ⟨_,_,complete j.1 z d⟩
theorem seven (z : Dissection s 7 ps) : ∃c f,Complex s 7 ps c f :=
  extract (by unfold Floor69.Range;decide) z
theorem eight (z : Dissection s 8 ps) : ∃c f,Complex s 8 ps c f :=
  extract (by unfold Floor69.Range;decide) z
theorem nine (z : Dissection s 9 ps) : ∃c f,Complex s 9 ps c f :=
  extract (by unfold Floor69.Range;decide) z

#print axioms links
#print axioms complete
#print axioms extract
#print axioms seven
#print axioms eight
#print axioms nine
end Fan70
