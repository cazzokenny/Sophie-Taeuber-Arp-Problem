import IntegerModel
import Plus.ContactFinal

/- 1. Transport -/
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75
namespace Transfer76
open ContactOrder.Normal
set_option maxHeartbeats 3200000
variable {s t : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {r a b i : Nat} {vs zs xs : List V} {M : V → Word}
variable {D0 : V → Box → D} {e y : Pick} {d : D}
variable (G : Geometry s k ps c f r ys vs M D0)

abbrev Axis := ContactOrder.Normal
def backwards : Axis → Axis
  | .x => .ny | .z => .x | .y => .z | .nx => .y | .nz => .nx | .ny => .nz
def swap : Axis → Axis
  | .x => .y | .z => .z | .y => .x | .nx => .ny | .nz => .nz | .ny => .nx
def steps : Nat → Axis → Axis
  | 0,n => n
  | j+1,n => steps j (backwards n)
def pull (j : Nat) (n : Axis) :=
  if j<6 then steps (j%6) n else swap (steps (j%6) n)

theorem levelStep (p : Box) (n : Axis) :
    ContactOrder.level (Poly.turn p) n=ContactOrder.level p (backwards n) := by
  cases n <;> simp [Poly.turn,ContactOrder.level,backwards]

theorem levelSteps (p : Box) (j : Nat) (n : Axis) :
    ContactOrder.level (Poly.turns p j) n=ContactOrder.level p (steps j n) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => rw [Poly.turns,steps,levelStep,ih]

theorem levelPull (p : Box) (j : Nat) (n : Axis) :
    ContactOrder.level (Poly.oriented p j) n=ContactOrder.level p (pull j n) := by
  rw [Poly.oriented,levelSteps,pull]
  split
  · rfl
  cases steps (j%6) n <;> rfl

theorem pullOpp (j : Nat) (n : Axis) :
    pull j (ContactOrder.opp n)=ContactOrder.opp (pull j n) := by
  have e (u : Nat) (v : Axis) : steps u (ContactOrder.opp v)=ContactOrder.opp (steps u v) := by
    induction u generalizing v with
    | zero => rfl
    | succ u ih =>
      rw [steps,steps,show backwards (ContactOrder.opp v)=ContactOrder.opp (backwards v) by cases v <;> rfl,ih]
  unfold pull
  rw [e]
  split
  · rfl
  cases steps (j%6) n <;> rfl

def orientedAt (t : Int) (p : Box) := Poly.turns (Trident.backwards p) t.toNat
def axis (i : Int) := ContactOrder.toNormal i.toNat

theorem same (t : Int) (l : ps.Perm ys) : SameLayout ps (ys.map (orientedAt t)) := by
  have w (u : Nat) : Screen.frame (fun p => Poly.turns (Trident.backwards p) u) := by
    induction u with
    | zero =>
      refine ⟨9,by decide,?_⟩
      intro p
      simp [Poly.turns,Poly.oriented,Poly.turn,mirror,Trident.backwards]
    | succ u ih => exact Screen.rotate ih
  obtain ⟨j,g,h⟩ := w t.toNat
  have eq : orientedAt t=(fun p => Poly.oriented p j) := funext h
  exact ⟨j,g,by rw [eq];exact l.map _⟩

theorem matchesAxis (z : 0≤t) (u : t<6) (p : Box) (d : D) :
    ContactOrder.level (orientedAt t p) (axis (shift t d))=H p (rd d) ∧
    ContactOrder.level (orientedAt t p) (ContactOrder.opp (axis (shift t d)))=H p (rev (rd d)) := by
  have a : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;> cases d <;>
    simp [orientedAt,axis,shift,code,ContactOrder.level,ContactOrder.opp,ContactOrder.toNormal,
      Trident.backwards,Poly.turns,Poly.turn,H,rd,rev]

end Transfer76

/- 2. Certify -/
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75
namespace Transfer76
open ContactOrder.Normal
set_option maxHeartbeats 3200000
variable {s t : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {r a b i : Nat} {vs zs xs : List V} {M : V → Word}
variable {D0 : V → Box → D} {e y : Pick} {d : D}
variable (G : Geometry s k ps c f r ys vs M D0)

variable {X : Table} {rs : List Box} {π : List Nat}

def Contacts (X : Table) (rs : List Box) :=
  ∀e∈X.flatten,ContactOrder.level (atId rs e.a) (axis e.d)+
    ContactOrder.level (atId rs e.b) (ContactOrder.opp (axis e.d))=0

include G in
theorem placed (g : Dissection s k ps) (z : 0≤t) (h : t<6) (sub : xs⊆vs) :
    Contacts (xs.map (block ys M D0 t)) (ys.map (orientedAt t)) := by
  intro e i
  obtain ⟨u,j,k⟩ := List.mem_flatten.mp i
  obtain ⟨v,l,rfl⟩ := List.mem_map.mp j
  obtain ⟨p,m,q,n,a,rfl⟩ := decodePick G g (sub l) k
  have y (p : Box) (m : p∈ps) : atId (ys.map (orientedAt t)) (pos ys p)=orientedAt t p := by
    rw [atId,List.getElem?_map,lookup (G.chart.tiles.subset m)];rfl
  have r0 := line G.raw.input.placed.toDivision m n (G.labels _ (sub l) _ m _ n a)
  simp only [y p m,y q n,(matchesAxis z h p _).1,(matchesAxis z h q _).2]
  omega

def reads (π : List Nat) (j : Nat) (e : Pick) (a : ContactOrder.Dart) :=
  (π[a.1]?=some e.a ∧ π[a.2.1]?=some e.b ∧ pull j a.2.2=axis e.d) ∨
  (π[a.1]?=some e.b ∧ π[a.2.1]?=some e.a ∧ pull j a.2.2=ContactOrder.opp (axis e.d))

/-- This comparison has no positions or side length. A single permutation
and a single dihedral action must work simultaneously for every dart. -/
def Matches (k : Nat) (X : Table) :=
  ∃w∈ContactOrder.records,∃π : List Nat,π.Perm (List.range k) ∧
    ∃j,j<12 ∧ ∀a∈w.flatMap ContactOrder.darts,∃e∈X.flatten,reads π j e a

def arrange (rs : List Box) (π : List Nat) (j : Nat) :=
  π.map (fun i => Poly.oriented (atId rs i) j)

theorem arranged (j : Nat) (k0 : rs.length=k) (l : π.Perm (List.range k)) :
    SameLayout rs (arrange rs π j) := by
  have y : (List.range k).map (atId rs)=rs := by
    apply List.ext_getElem?
    intro i
    by_cases e : i<k
    · have h := List.getElem?_eq_getElem (show i<rs.length by omega)
      rw [List.getElem?_map,List.getElem?_range e,Option.map_some,atId,h,Option.getD_some]
    rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
  have g : Screen.frame (fun p => Poly.oriented p j) := by
    have r (n : Nat) : Screen.frame (fun p => Poly.turns (if j<6 then p else mirror p) n) := by
      induction n with
      | zero =>
        by_cases t : j<6
        · exact ⟨0,by decide,by intro p;simp [t,Poly.oriented,Poly.turns]⟩
        exact ⟨6,by decide,by intro p;simp [t,Poly.oriented,Poly.turns]⟩
      | succ n ih => exact Screen.rotate ih
    exact r (j%6)
  obtain ⟨u,b,e⟩ := g
  have z0 := l.symm.map (atId rs)
  rw [y] at z0
  refine ⟨u,b,?_⟩
  have eq : (fun p => Poly.oriented p j)=(fun p => Poly.oriented p u) := funext e
  rw [←eq]
  simpa only [arrange,List.map_map,Function.comp_def] using z0.map (fun p => Poly.oriented p j)

theorem sampleAt (rs : List Box) (j : Nat) (h : π[i]?=some a) :
    ContactOrder.atBox (arrange rs π j) i=Poly.oriented (atId rs a) j := by
  rw [ContactOrder.atBox,List.getD_eq_getElem?_getD,arrange,List.getElem?_map,h];rfl

theorem save (c0 : Contacts X rs) (z : rs.length=k) (w : Matches k X) :
    ContactOrder.retained rs := by
  obtain ⟨y,m,π,l,j,_,w⟩ := w
  refine ⟨y,m,_,arranged j z l,?_⟩
  intro a i
  obtain ⟨e,h,t⟩ := w a i
  have u := c0 _ h
  rcases t with ⟨b,f,t0⟩|⟨b,f,t0⟩ <;>
    rw [sampleAt rs j b,sampleAt rs j f,levelPull,levelPull,pullOpp,t0]
  · omega
  have e0 (n : Axis) : ContactOrder.opp (ContactOrder.opp n)=n := by cases n <;> rfl
  rw [e0];omega

end Transfer76

/- 3. FinalScreen -/
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75
namespace Transfer76
set_option maxHeartbeats 3200000
variable {s t : Int} {k : Nat} {ps ys : List Box} {c : Graph} {f : V → Box}
variable {p q u : Box} {v w : V} {r a b i : Nat} {vs zs xs : List V} {M : V → Word}
variable {D0 : V → Box → D} {e y : Pick} {d : D}
variable (G : Geometry s k ps c f r ys vs M D0)

theorem reorderMap {α β : Type} {F : α → β} {l : List α} {w : List β}
    (h : w.Perm (l.map F)) : ∃u : List α,u.Perm l ∧ u.map F=w := by
  generalize eq : l.map F=L at h
  induction h generalizing l with
  | nil =>
    have : l=[] := List.map_eq_nil_iff.mp eq
    subst l;exact ⟨[],.nil,rfl⟩
  | cons a _ ih =>
    cases l with
    | nil => contradiction
    | cons b l =>
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      obtain ⟨u,g,m⟩ := ih e
      exact ⟨b::u,g.cons b,by rw [List.map_cons,m]⟩
  | swap a b k =>
    match l with
    | [] | [_] => simp at eq
    | x::y::l =>
      simp only [List.map_cons,List.cons.injEq] at eq
      exact ⟨y::x::l,.swap _ _ _,by simp only [List.map_cons,eq.1,eq.2.1,eq.2.2]⟩
  | trans _ _ ih ig =>
    obtain ⟨u,g,m⟩ := ig eq
    obtain ⟨y,i,t⟩ := ih m
    exact ⟨y,i.trans g,t⟩

/-- A remaining check on generated objects. The search may choose a visit
order and an anchor. Every table must either fail a necessary condition or
have an explicit match against the terminal records. -/
def Screens (s : Int) (k : Nat) (accept : Table → Prop) :=
  ∀r,4≤r → r≤k → ∀ws∈Polygon72.candidates r k,∃ws',List.Perm ws' ws ∧ ∃pin : Arc,
    ∀X∈fast r k pin ws',Feasible s r k X → accept X

theorem survives (a : Floor69.Range k) (g : Dissection s k ps) {accept : Table → Prop}
    (l : Screens s k accept) :
    ∃X,accept X ∧ ∃rs,SameLayout ps rs ∧ rs.length=k ∧ Contacts X rs := by
  obtain ⟨c,f,r,ys,vs,M,D0,b,z,h⟩ := exhaustive a g
  obtain ⟨ws,y,pin,u⟩ := l _ b.chart.count.2.1 b.chart.count.2.2 _ z
  obtain ⟨xs,e,rfl⟩ := reorderMap y
  obtain ⟨t,t0,t1,o⟩ := h pin
  have w := o xs e
  rw [←fastEq] at w
  have j := (List.reverse_perm xs).trans e
  have x := u _ w ⟨_,tables _ _ _ _ _,verified b g j t0 t1,
    fun _ i => readRows b g j t0 t1 i⟩
  exact ⟨_,x,_,same t b.chart.tiles,by rw [List.length_map,←b.chart.tiles.length_eq,g.count],
    placed b g t0 t1 j.subset⟩

def SmallCheck (k : Nat) := ∀s,0<s → Screens s k (fun _ => False)
def NineCheck := ∀s : Nat,0<s → 3∣s → s≤504 → Screens s 9 (Matches 9)

theorem noSmall (a : Floor69.Range k) (e : SmallCheck k) : ¬Attainable k := by
  rintro ⟨s,ps,g⟩
  obtain ⟨_,y,_⟩ := survives a g (e s g.side)
  exact y

theorem coverage (w : NineCheck) : ContactOrder.Coverage := by
  intro s ps g j h _ _
  obtain ⟨X,y,rs,l,b,i⟩ := survives (by unfold Floor69.Range;decide) g
    (w s (by have := g.side;omega) j h)
  obtain ⟨z,m,qs,f,t⟩ := save i b y
  exact ⟨z,m,qs,Screen.composition l f,t⟩

theorem atMost (w : NineCheck) {s : Nat} (g : Dissection s 9 ps) :
    504≤s ∧ (s=504 → ∃t∈layouts,SameLayout ps t) :=
  ContactOrder.fromCoverage (coverage w) g

#print axioms coverage
#print axioms atMost
#print axioms noSmall
end Transfer76
