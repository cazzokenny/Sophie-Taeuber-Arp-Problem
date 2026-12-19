import PolygonEnumeration

/- 1. Measure -/
open Poly hiding L R step
open HalfNet hiding start
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72
namespace Turn73
set_option maxHeartbeats 3500000
variable {s : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {i j d : D} {r : Nat} {vs : List V} {M : V → Word}


noncomputable def gap (p : Box) (v : V) := tot dirs (fun d => tag (p.has (A v d)))
noncomputable def bend (p : Box) (v : V) := tot dirs (fun d => tag (start p d=v))
noncomputable def total (c : Graph) (p : Box) := tot c.nodes (bend p)

def exitSide (p : Box) (v : V) (i : D) := p.has (B v i) ∧ ¬p.has (A v i)

theorem startSpin (p : Box) (d : D) : start (turn p) (nxt d)=spin (start p d) := by
  cases d <;> simp [turn,start,spin,nxt] <;> omega

theorem spinEq (v w : V) : spin v=spin w ↔ v=w := by
  cases v;cases w;simp only [spin,V.mk.injEq];omega

theorem sameTot {F G : D → Int} (e : ∀d,F d=G (nxt d)) : tot dirs F=tot dirs G := by
  rw [changeTot (fun d _ => e d)]
  simp only [dirs,consTot,nilTot,nxt];omega

theorem gapSpin (p : Box) (v : V) : gap p v=gap (turn p) (spin v) :=
  sameTot (fun d => congrArg tag (propext (rotated p v d).1))

theorem bendSpin (p : Box) (v : V) : bend p v=bend (turn p) (spin v) := by
  apply sameTot;intro d
  rw [startSpin,spinEq]

theorem baseEntry (h : sideAt p v E) :
    v.y=p.c ∧ v.x<p.b ∧ p.e≤v.z ∧ v.z<p.f ∧ p.a≤v.x := by
  simp only [sideAt,A,B,Box.has,V.z,nxt,rev] at *;omega

theorem eastGap (ok : p.ok) (h : sideAt p v E) :
    gap p v=1+tag (p.a<v.x)+tag (p.e<v.z) := by
  have t := baseEntry h
  have u : p.has (A v N) ↔ p.a<v.x := by have := h.1;simp only [A,Box.has,V.z] at *;omega
  have w : p.has (A v L) ↔ p.e<v.z := by
    have := h.1
    simp only [A,Box.has,V.z,Box.ok] at *;omega
  have x : ¬p.has (A v W) := by simp only [A,Box.has] at *;omega
  have y : ¬p.has (A v S) := by simp only [A,Box.has] at *;omega
  have z : ¬p.has (A v R) := by simp only [A,Box.has] at *;omega
  simp only [gap,dirs,consTot,nilTot,yes h.1,u,w,no x,no y,no z]
  omega

theorem eastBend (ok : p.ok) (h : sideAt p v E) :
    bend p v=tag (p.e=v.z)+tag (p.a=v.x) := by
  have t := baseEntry h
  have he : start p E=v ↔ p.e=v.z := by
    cases v;simp only [start,V.mk.injEq,V.z] at *;omega
  have hr : start p R=v ↔ p.a=v.x := by
    cases v;simp only [start,V.mk.injEq,V.z,Box.ok] at *;omega
  have hn : start p N≠v := by cases v;simp only [start,Ne,V.mk.injEq] at *;omega
  have hl : start p L≠v := by cases v;simp only [start,Ne,V.mk.injEq] at *;omega
  have hw : start p W≠v := by cases v;simp only [start,Ne,V.mk.injEq,Box.ok] at *;omega
  have hs : start p S≠v := by cases v;simp only [start,Ne,V.mk.injEq,Box.ok] at *;omega
  simp only [bend,dirs,consTot,nilTot,he,hr,no hn,no hl,no hw,no hs]
  omega

end Turn73

/- 2. Bend -/
open Poly hiding L R step
open HalfNet hiding start
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72
namespace Turn73
set_option maxHeartbeats 3500000
variable {s : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {i j d : D} {r : Nat} {vs : List V} {M : V → Word}


def span (d i : D) (n : Int) :=
  (i=nxt d ∧ n=1) ∨ (i=nxt (nxt d) ∧ n=2) ∨ (i=rev d ∧ n=3)

/-- The entrance and exit rays enclose one, two or three unit sectors.
The remaining turn counts support vertices, with multiplicity. -/
structure Sector (p : Box) (v : V) (d : D) : Prop where
  bounds : 1≤gap p v ∧ gap p v≤3
  sum : gap p v+bend p v=3
  sharp : 0<bend p v ↔ start p d=v
  arc : ∀i,exitSide p v i → span d i (gap p v)

theorem east (ok : p.ok) (h : sideAt p v E) : Sector p v E := by
  have t := baseEntry h
  have e : start p E=v ↔ p.e=v.z := by
    cases v;simp only [start,V.mk.injEq,V.z] at *;omega
  have z := h.1
  constructor
  · rw [eastGap ok h];have := boundsTag (p.a<v.x);have := boundsTag (p.e<v.z);omega
  · rw [eastGap ok h,eastBend ok h]
    simp only [tag];omega
  · rw [eastBend ok h,e];simp only [tag]
    unfold Box.ok at ok;unfold V.z at *;omega
  intro i w;rw [eastGap ok h]
  cases i <;> simp [span,nxt,rev,exitSide,Box.has,A,B,tag,V.z,Box.ok] at t ok z w ⊢ <;> omega

theorem allDirs (F : D → Prop) (base : F E) (move : ∀d,F (nxt d) → F d) (d : D) : F d := by
  have r := move R base
  have s := move S r
  have w := move W s
  have l := move L w
  have n := move N l
  cases d <;> assumption

theorem arcSpin (d i : D) (n : Int) : span (nxt d) (nxt i) n ↔ span d i n := by
  cases d <;> cases i <;> simp [span,nxt,rev]

theorem atSide (ok : p.ok) (h : sideAt p v d) : Sector p v d := by
  let F := fun t => ∀(q : Box) w,q.ok → sideAt q w t → Sector q w t
  have step (t) (u : F (nxt t)) : F t := by
    intro q w g k
    have i := u (turn q) (spin w) (turnOk g) ⟨(rotated _ _ _).1.mp k.1,
      fun z => k.2 ((rotated _ _ _).2.mpr z)⟩
    have e := i.bounds
    have y := i.sum
    have n := i.sharp
    rw [startSpin,spinEq] at n
    refine ⟨by rw [gapSpin];exact e,by rw [gapSpin,bendSpin];exact y,
      by rw [bendSpin];exact n,?_⟩
    intro l r
    rw [gapSpin,←arcSpin]
    exact i.arc _ ⟨(rotated _ _ _).2.mp r.1,fun z => r.2 ((rotated _ _ _).1.mpr z)⟩
  exact allDirs F (fun _ _ g j => east g j) step d p v ok h

theorem noDeep (a : Atlas (hex s) ps [c]) (m : p∈ps) (i : v∈c.nodes) : ¬Deep p v := by
  intro w
  obtain ⟨d,_,_,t,_⟩ := (a.placed _ List.mem_cons_self).reduced _ i
  exact (a.part List.mem_cons_self t).2 ⟨_,m,allGates w d⟩

theorem sectorAt (a : Atlas (hex s) ps [c]) (m : p∈ps) (i : v∈c.nodes) (l : touch p v) :
    1≤gap p v ∧ gap p v≤3 ∧ gap p v+bend p v=3 := by
  obtain ⟨d,t⟩ := Dual69.entry (a.ok _ m) l (noDeep a m i)
  have y := atSide (a.ok _ m) t
  exact ⟨y.bounds.1,y.bounds.2,y.sum⟩

theorem aroundSix (a : Atlas (hex s) ps [c]) (i : v∈c.nodes) :
    tot ps (fun p => gap p v)=6 := by
  have u (d : D) (_i : d∈dirs) : tot ps (fun p => tag (p.has (A v d)))=1 := by
    rw [once a.toDivision.nodup _ (fun _ m _ n => a.toDivision.one m n)]
    exact yes (a.toDivision.get (allGates ((a.placed _ List.mem_cons_self).core _ i) d).1)
  unfold gap;rw [swapTot,changeTot u,oneTot];rfl

end Turn73

/- 3. Points -/
open Poly hiding L R step
open HalfNet hiding start
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72
namespace Turn73
set_option maxHeartbeats 3500000
variable {s : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {i j d : D} {r : Nat} {vs : List V} {M : V → Word}


theorem supportPoint (ok : p.ok) (d : D) : touch p (start p d) ∧ ¬Deep p (start p d) := by
  cases d <;> simp only [touch,start,Deep,V.z,Box.ok] at * <;> omega

theorem sharpPoint (d : D) : 0<bend p (start p d) :=
  someTag (P:=fun i => start p i=start p d) (allD d) rfl

theorem exitAtPoint (ok : p.ok) (t : touch p v) (y : ¬Deep p v) :
    ∃i,exitSide p v i := by
  obtain ⟨i,w⟩ := Dual69.entry (p:=Trident.backwards p) (v:=rv v)
    (by simp only [Trident.backwards,Box.ok] at ok ⊢;omega)
    (by simp only [Trident.backwards,touch,rv,V.z] at t ⊢;omega)
    (by simp only [Trident.backwards,Deep,rv,V.z] at y ⊢;omega)
  have z := reflectCells p (rv v) i
  rw [vv] at z
  exact ⟨rd i,z.1.mp w.1,fun u => w.2 (z.2.mpr u)⟩

theorem cutFront (a : Division (hex s) ps) (m : p∈ps) (y : Deep (hex s) v)
    (z : sideAt p v d) : cuts (hex s) ps v d := by
  obtain ⟨q,n,t⟩ := a.get (allGates y d).2
  exact Flanks.cut a m n (fun e => z.2 (e.symm ▸ t)) ⟨z.1,t⟩

theorem cutBack (a : Division (hex s) ps) (m : p∈ps) (y : Deep (hex s) v)
    (z : exitSide p v d) : cuts (hex s) ps v d := by
  obtain ⟨q,n,t⟩ := a.get (allGates y d).1
  exact Flanks.cut a n m (fun e => z.2 (e ▸ t)) ⟨t,z.1⟩

theorem stops (a : Atlas (hex s) ps [c]) (y : Deep (hex s) v) (notNode : v∉c.nodes)
    (u : cuts (hex s) ps v d) : ¬Stop s ps v := by
  obtain ⟨e,i,t⟩ := Dual69.ray a u
  obtain ⟨b,d⟩ := (a.placed _ List.mem_cons_self).ends _ i
  rcases t with (⟨rfl,_⟩|⟨rfl,_⟩)|t
  · exact (notNode (b.mp y)).elim
  · exact (notNode (d.mp y)).elim
  exact noStop a i t.1

theorem flat (h : span i j (gap p v)) (k : j=i ∨ j=rev i) : gap p v=3 := by
  have n : nxt i≠i ∧ nxt i≠rev i ∧ nxt (nxt i)≠i ∧ nxt (nxt i)≠rev i := by
    cases i <;> decide
  unfold span at h;grind

theorem vertexNode (h : Atlas (hex s) ps [c]) (m : p∈ps) (d : D) :
    start p d∈c.nodes ↔ Deep (hex s) (start p d) := by
  refine ⟨(h.placed _ List.mem_cons_self).core _,?_⟩
  intro y
  apply Classical.byContradiction;intro no
  have ok := h.ok _ m
  obtain ⟨r,z⟩ := supportPoint ok d
  obtain ⟨i,u⟩ := Dual69.entry ok r z
  obtain ⟨j,t⟩ := exitAtPoint ok r z
  have v0 := cutFront h.toDivision m y u
  have v1 := cutBack h.toDivision m y t
  have h0 := atSide ok u
  have := flat (h0.arc _ t) (onlyDir h.toDivision (stops h y no v0) v0 v1)
  have := h0.sum
  have := sharpPoint (p:=p) d
  omega

theorem totalEq (h : Atlas (hex s) ps [c]) (m : p∈ps) :
    total c p=tot dirs (fun d => tag (Deep (hex s) (start p d))) := by
  unfold total bend
  rw [swapTot]
  apply changeTot;intro d _
  rw [Net45.delta (h.placed _ List.mem_cons_self).nv,vertexNode h m]

theorem innerSix (h : Atlas (hex s) ps [c]) (m : p∈ps) (b : Core s p) : total c p=6 := by
  have all (d : D) (_ : d∈dirs) : tag (Deep (hex s) (start p d))=1 := by
    have t := (supportPoint (h.ok _ m) d).1
    apply yes
    simp only [Deep,Core,hex,touch] at t b ⊢;omega
  rw [totalEq h m,changeTot all,oneTot];rfl

end Turn73

/- 4. Turns -/
open Poly hiding L R step
open HalfNet hiding start
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72
namespace Turn73
set_option maxHeartbeats 3500000
variable {s : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {i j d : D} {r : Nat} {vs : List V} {M : V → Word}


theorem borderFour (h : Atlas (hex s) ps [c]) (m : p∈ps) (b : Outer s p) : total c p≤4 := by
  have n : ¬Core s p := fun k => k.no b
  let F := fun d => tag (Deep (hex s) (start p d))
  have hi (d) : F d ≤ 1 := (boundsTag _).2
  have h0 : p.a≤ -s → F S=0 ∧ F R=0 := by
    intro a;constructor <;> apply no <;> simp only [Deep,hex,start,V.z] <;> omega
  have h1 : s≤p.b → F N=0 ∧ F L=0 := by
    intro a;constructor <;> apply no <;> simp only [Deep,hex,start,V.z] <;> omega
  have h2 : p.c≤ -s → F E=0 ∧ F N=0 := by
    intro a;constructor <;> apply no <;> simp only [Deep,hex,start,V.z] <;> omega
  have h3 : s≤p.d → F W=0 ∧ F S=0 := by
    intro a;constructor <;> apply no <;> simp only [Deep,hex,start,V.z] <;> omega
  have h4 : p.e≤ -s → F R=0 ∧ F E=0 := by
    intro a;constructor <;> apply no <;> simp only [Deep,hex,start,V.z] <;> omega
  have h5 : s≤p.f → F L=0 ∧ F W=0 := by
    intro a;constructor <;> apply no <;> simp only [Deep,hex,start,V.z] <;> omega
  rw [totalEq h m]
  change tot dirs F≤4
  simp only [dirs,consTot,nilTot]
  have := hi E;have := hi N;have := hi L;have := hi W;have := hi S;have := hi R
  unfold Core at n
  omega

noncomputable def corners (c : Graph) (p : Box) :=
  tot c.nodes (fun v => tag (0<bend p v))

theorem positiveTurns (j : Floor69.Range k) (g : Dissection s k ps)
    (h : Atlas (hex s) ps [c]) (m : p∈ps) (b : Core s p) : 4≤corners c p := by
  have ok := h.ok _ m
  let F := fun d v => 0<length p d ∧ start p d=v
  have bound : Dual69.sides p ≤ tot dirs (fun d => tot c.nodes (fun v => tag (F d v))) := by
    apply minTot
    intro d _
    by_cases e : 0<length p d
    · rw [yes e]
      have t := (supportPoint ok d).1
      have r : start p d∈c.nodes := (vertexNode h m d).mpr (by
        simp only [Core,Deep,hex,touch] at t b ⊢;omega)
      exact someTag r ⟨e,rfl⟩
    rw [no e,←zeroTot c.nodes]
    exact minTot (fun _ _ => (boundsTag _).1)
  rw [swapTot] at bound
  refine Int.le_trans (Int.le_trans (atLeastFour j g m) bound) ?_
  apply minTot;intro v _
  rw [once ds _ (by
    rintro d _ i _ ⟨u,rfl⟩ ⟨t,e⟩
    exact uniqueEntry (begins ok u) (e ▸ begins ok t))]
  by_cases z : ∃d∈dirs,F d v
  · obtain ⟨d,_,_,rfl⟩ := z
    rw [yes (sharpPoint d)]
    exact (boundsTag _).2
  rw [no z]; exact (boundsTag _).1

theorem away (ok : p.ok) (n : ¬touch p v) : bend p v=0 := by
  unfold bend
  rw [←zeroTot dirs]
  exact changeTot (fun d _ => no (fun e => n (e ▸ (supportPoint ok d).1)))

theorem turnBound (h : Atlas (hex s) ps [c]) (m : p∈ps) (i : v∈c.nodes) :
    0≤bend p v ∧ bend p v≤2 := by
  by_cases o : touch p v
  · have := sectorAt h m i o;omega
  rw [away (h.ok _ m) o];omega

end Turn73

/- 5. Supports -/
open Poly hiding L R step
open HalfNet hiding start
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72
namespace Turn73
set_option maxHeartbeats 3500000
variable {s : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {i j d : D} {r : Nat} {vs : List V} {M : V → Word}


/-- Outward support, indexed by the oriented side with the tile on the left. -/
def H (p : Box) : D → Int
  | E => -p.c | N => p.b | L => p.f | W => p.d | S => -p.a | R => -p.e

theorem lengthEq (p : Box) (d : D) :
    length p d=H p (prev d)+H p (nxt d)-H p d := by
  cases d <;> simp only [length,H,nxt,prev] <;> omega

theorem leSupport (z : Under p (hex s)) (d : D) : H p d≤s := by
  cases d <;> simp only [Under,hex,H] at z ⊢ <;> omega

theorem nonneg (ok : p.ok) (d : D) : 0≤length p d := by
  cases d <;> simp only [Box.ok,length] at ok ⊢ <;> omega

theorem skipped (ok : p.ok) (t : length p d=0) :
    0<length p (prev d) ∧ 0<length p (nxt d) ∧ start p d=start p (nxt d) := by
  cases d <;> simp only [Box.ok,length,prev,nxt,start,V.mk.injEq,true_and,and_true] at ok t ⊢ <;> omega

theorem pnext (d : D) : prev (nxt d)=d := by cases d <;> rfl
theorem nprev (d : D) : nxt (prev d)=d := by cases d <;> rfl

theorem wall (a : H p d=s) :
    ¬Deep (hex s) (start p d) ∧ ¬Deep (hex s) (start p (nxt d)) := by
  cases d <;> simp only [H,Deep,hex,start,V.z,nxt] at a ⊢ <;> omega

theorem tight (ok : p.ok) (sub : Under p (hex s)) (t : 0<length p d)
    (x : ¬Deep (hex s) (start p d)) :
    H p d=s ∨ H p (prev d)=s ∨ (length p (prev d)=0 ∧ H p (prev (prev d))=s) := by
  cases d <;> simp only [Under,Box.ok,Deep,H,hex,length,start,V.z,prev] at ok sub t x ⊢ <;> omega

def enter (s : Int) (p : Box) (d : D) :=
  0<length p d ∧ H p d<s ∧ ¬Deep (hex s) (start p d)

def leave (s : Int) (p : Box) (d : D) :=
  0<length p d ∧ H p d<s ∧ ¬Deep (hex s) (start p (nxt d))

theorem inward (ok : p.ok) (sub : Under p (hex s)) (t : enter s p d) :
    Launch s p (start p d) d := by
  refine ⟨t.2.2,?_,begins ok t.1⟩
  cases d <;> simp only [Under,Box.ok,hex,length,H,enter,start,both,A,B,Box.has,nxt,rev] at ok sub t ⊢ <;> omega

theorem outgoing (ok : p.ok) (sub : Under p (hex s)) (t : leave s p d) :
    both (hex s) (start p (nxt d)) (rev d) ∧ exitSide p (start p (nxt d)) (rev d) := by
  cases d <;> simp only [Under,Box.ok,hex,length,H,leave,start,both,exitSide,A,B,Box.has,nxt,rev] at ok sub t ⊢ <;> omega

theorem marked (ok : p.ok) (sub : Under p (hex s)) (a : Launch s p v d) :
    v=start p d ∧ enter s p d := by
  have t : v=start p d ∧ 0<length p d ∧ H p d<s := by
    cases v;cases d <;> simp only [Under,Box.ok,hex,length,H,start,Launch,Deep,V.z,both,sideAt,A,B,
      Box.has,nxt,rev,V.mk.injEq] at ok sub a ⊢ <;> omega
  exact ⟨t.1,t.2.1,t.2.2,t.1 ▸ a.1⟩

theorem endMarked (ok : p.ok) (sub : Under p (hex s)) (t : ¬Deep (hex s) v)
    (a : both (hex s) v (rev d)) (z : exitSide p v (rev d)) :
    v=start p (nxt d) ∧ leave s p d := by
  have e : v=start p (nxt d) ∧ 0<length p d ∧ H p d<s := by
    cases v;cases d <;> simp only [Under,Box.ok,hex,length,H,start,Deep,V.z,both,exitSide,A,B,
      Box.has,nxt,rev,V.mk.injEq] at ok sub a z t ⊢ <;> omega
  exact ⟨e.1,e.2.1,e.2.2,e.1 ▸ t⟩

end Turn73

/- 6. Balance -/
open Poly hiding L R step
open HalfNet hiding start
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72
namespace Turn73
set_option maxHeartbeats 3500000
variable {s : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {i j d : D} {r : Nat} {vs : List V} {M : V → Word}

open scoped Classical

def tariff (s a b : Int) := if a=s then 2*b-s else 3*s-2*a
noncomputable def front (s : Int) (p : Box) (d : D) :=
  if 0<length p d ∧ ¬Deep (hex s) (start p d) then tariff s (H p d) (H p (prev d)) else 0
noncomputable def back (s : Int) (p : Box) (d : D) :=
  if 0<length p d ∧ ¬Deep (hex s) (start p (nxt d)) then tariff s (H p d) (H p (nxt d)) else 0
noncomputable def cost (s : Int) (p : Box) (d : D) :=
  if Deep (hex s) (start p d) then 0 else 2*s

/-- A zero length side passes a contribution through to the next side. -/
noncomputable def carry (s : Int) (p : Box) (d : D) :=
  if length p d=0 then back s p (prev d)-cost s p d else 0

theorem regularPair {a b : Int} (h : a=s ∨ b=s) :
    tariff s a b + tariff s b a=2*s := by
  unfold tariff;split <;> split <;> omega

theorem shortPair {a b t : Int} (z : 0<s) (e : a+b=t) (l : t≤s)
    (h : a=s ∨ t=s ∨ b=s) : tariff s a t + tariff s b t=4*s := by
  unfold tariff;split <;> split <;> omega

theorem direct (ok : p.ok) (sub : Under p (hex s)) (i : 0<length p d)
    (j : 0<length p (prev d)) :
    front s p d+back s p (prev d)=cost s p d := by
  simp only [front,back,cost,nprev,i,j,true_and]
  by_cases e : Deep (hex s) (start p d)
  · simp [e]
  simp only [e,not_false_eq_true,if_true,if_false]
  apply regularPair
  have := tight ok sub i e
  omega

theorem through (z : 0<s) (ok : p.ok) (sub : Under p (hex s)) (i : 0<length p d)
    (j : length p (prev d)=0) :
    front s p d+back s p (prev (prev d))=cost s p d+cost s p (prev d) := by
  obtain ⟨u,_,e⟩ := skipped ok j
  rw [nprev] at e
  simp only [front,back,cost,nprev,i,u,e,true_and]
  by_cases y : Deep (hex s) (start p d)
  · simp [y]
  simp only [y,not_false_eq_true,if_true,if_false]
  have w := lengthEq p (prev d)
  rw [nprev] at w
  have k := tight ok sub i y
  have t := shortPair (a:=H p d) (b:=H p (prev (prev d))) z
    (by omega) (leSupport sub (prev d)) (by omega)
  omega

theorem balance (z : 0<s) (ok : p.ok) (sub : Under p (hex s)) (d : D) :
    front s p d+back s p (prev d)+carry s p (prev d)-carry s p d=cost s p d := by
  rcases (show 0=length p d ∨ 0<length p d by have := nonneg ok d;omega) with u|i
  · have l := (skipped ok u.symm).1
    have n : length p (prev d)≠0 := by omega
    have y : front s p d=0 := by unfold front;split <;> first | rfl | omega
    rw [y];simp only [carry,u.symm,n,if_true,if_false];omega
  have n : length p d≠0 := by omega
  simp only [carry,n,if_false]
  split
  next e =>
    have y : back s p (prev d)=0 := by unfold back;split <;> first | rfl | omega
    have := through z ok sub i e;omega
  next e => have := nonneg ok (prev d);have := direct ok sub i (by omega);omega

theorem summed (z : 0<s) (ok : p.ok) (sub : Under p (hex s)) :
    tot dirs (fun d => front s p d+back s p d)=tot dirs (cost s p) := by
  have t := changeTot (l:=dirs) (fun d _ => balance z ok sub d)
  simp only [dirs,consTot,nilTot,prev] at t ⊢
  omega

end Turn73

/- 7. Arcs -/
open Poly hiding L R step
open HalfNet hiding start
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72
namespace Turn73
set_option maxHeartbeats 3500000
variable {s : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {i j d : D} {r : Nat} {vs : List V} {M : V → Word}

open scoped Classical

def rim (s : Int) (p : Box) (d : D) := if H p d=s then length p d else 0
def arclength (s : Int) (p : Box) := tot dirs (rim s p)
noncomputable def charge (s : Int) (p : Box) (P : D → Prop) (d : D) :=
  if P d then 3*s-2*H p d else 0

theorem arcNonneg (ok : p.ok) (s : Int) : 0≤arclength s p := by
  rw [←zeroTot dirs]
  apply minTot;intro d _
  unfold rim;split
  · exact nonneg ok _
  exact Int.le_refl _

theorem sideBalance (ok : p.ok) (sub : Under p (hex s)) (d : D) :
    front s p d+back s p d=
      (rim s p d+rim s p d)+charge s p (enter s p) d+charge s p (leave s p) d := by
  have le := nonneg ok d
  by_cases e : H p d=s
  · have w := wall e
    simp [front,back,rim,charge,enter,leave,tariff,w.1,w.2,e]
    have := lengthEq p d
    split <;> omega
  have t : H p d<s := by have := leSupport sub d;omega
  simp [front,back,rim,charge,enter,leave,tariff,t,e]

theorem onlyOne {P : D → Prop} (h : P i) (uniq : ∀d,P d → d=i) :
    tot dirs (charge s p P)=3*s-2*H p i := by
  have f (d) (_ : d∈dirs) : charge s p P d=if d=i then 3*s-2*H p i else 0 := by
    unfold charge;by_cases e : d=i
    · subst d;simp [h]
    simp [e,show ¬P d from fun u => e (uniq d u)]
  rw [changeTot f]
  cases i <;> simp [dirs]

theorem factor {α : Type} (l : List α) (F : α → Int) (t : Int) :
    tot l (fun x => F x*t)=tot l F*t := by
  induction l <;> simp_all [Int.add_mul]

theorem budget (h : Atlas (hex s) ps [c]) (m : p∈ps) :
    tot dirs (cost s p)=(6-total c p)*(2*s) := by
  let F := fun d => tag (Deep (hex s) (start p d))
  have w (d) (_ : d∈dirs) : cost s p d=(1-F d)*(2*s) := by
    by_cases t : Deep (hex s) (start p d) <;> simp [cost,F,t,tag]
  rw [changeTot w,factor,subTot,oneTot,totalEq h m]
  rfl

theorem perimeter (h : Atlas (hex s) ps [c]) (m : p∈ps) (z : 0<s)
    (y : enter s p i) (l : ∀d,enter s p d → d=i)
    (x : leave s p j) (r : ∀d,leave s p d → d=j) :
    arclength s p=(3-total c p)*s+H p i+H p j := by
  have t := summed z (h.ok _ m) (h.sub m)
  rw [budget h m,changeTot (fun d _ => sideBalance (h.ok _ m) (h.sub m) d),
    addTot,addTot,addTot,onlyOne y l,onlyOne x r] at t
  unfold arclength
  simp only [Int.sub_mul,Int.mul_left_comm _ (2:Int)] at t ⊢
  omega
end Turn73

/- 8. Spokes -/
open Poly hiding L R step
open HalfNet hiding start
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72
namespace Turn73
set_option maxHeartbeats 3500000
variable {s : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {i j d : D} {r : Nat} {vs : List V} {M : V → Word}


theorem uniqueIn (a : Division (hex s) ps) (cy : Cycle s ps) (m : p∈ps) (n : q∈ps)
    (e : p≠q) (x : ¬Deep (hex s) v) (y : Flanks p q v i) (d) (z : enter s p d) : d=i := by
  have l := inward (a.ok _ m) (a.sub m) z
  obtain ⟨u,k,t⟩ := a.get l.2.1.2
  have b : Next s p u := ⟨fun w => l.2.2.2 (w.symm ▸ t),_,d,l.1,l.2.2.1,t⟩
  obtain rfl := cy.forwards _ m _ n _ k ⟨e,_,_,x,y⟩ b
  exact (uniqueLine a m n e y (i:=d) (v:=v) (w:=start p d) ⟨l.2.2.1,t⟩).1

theorem uniqueOut (a : Division (hex s) ps) (cy : Cycle s ps) (m : p∈ps) (n : q∈ps)
    (e : q≠p) (x : ¬Deep (hex s) v) (y : Flanks q p v i) (d) (z : leave s p d) :
    d=rev i := by
  obtain ⟨l,b⟩ := outgoing (a.ok _ m) (a.sub m) z
  obtain ⟨u,k,t⟩ := a.get l.1
  have f : Next s u p := ⟨fun w => b.2 (w ▸ t),_,rev d,z.2.2,t,b.1⟩
  obtain rfl := cy.backwards _ m _ n _ k ⟨e,_,_,x,y⟩ f
  have j := (uniqueLine a n m e y (i:=rev d) (w:=start p (nxt d)) ⟨t,b.1⟩).1
  rw [←j,flipDir]

theorem finish (a : Division (hex s) ps) (m : p∈ps) (n : q∈ps)
    (e : q≠p) (x : ¬Deep (hex s) v) (y : Flanks q p v i) :
    leave s p (rev i) := by
  apply (endMarked (a.ok _ m) (a.sub m) x _ _).2
  · rw [flipDir];exact (y.cut a n m e).1
  rw [flipDir];exact ⟨y.2,fun b => e (a.one n m y.1 b)⟩

theorem boundaryFormula (h : Complex s k ps c f) (z : 0<s)
    (m : p∈ps) (n : q∈ps) (l : u∈ps) (x : Next s p q) (y : Next s u p)
    (t : Flanks q p v i) (r : Flanks p u w j) :
    arclength s p=(3-total c p)*s+H p (rev i)+H p j := by
  have a := h.input.placed.toDivision
  have cy := h.input.ring
  obtain ⟨e,x0,d,k,b⟩ := x
  obtain ⟨a0,y0,g,t0,b0⟩ := y
  have eq := (uniqueLine a m n e b t.flip).1
  have eq' := (uniqueLine a l m a0 b0 r.flip).1
  subst d;subst g
  have l1 := (marked (a.ok _ m) (a.sub m) (Next.start a m n e k b)).2
  have l2 := finish a m l a0 t0 b0
  have l3 := perimeter h.input.placed m z l1 (uniqueIn a cy m n e k b)
    l2 (uniqueOut a cy m l a0 t0 b0)
  rw [flipDir] at l3
  exact l3

end Turn73
