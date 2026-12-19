import FaceCycles
import Words

/- 1. Forest -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Disk71
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}

abbrev Ink := Box → Box → Int

/-- An integer circulation on the labelled vertex set. -/
structure Current (ps : List Box) (D : Ink) : Prop where
  skew : ∀p q,D p q = -D q p
  law : ∀p∈ps,tot ps (D p)=0

def Carried (ps : List Box) (E : Edges) (D : Ink) :=
  ∀p∈ps,∀q∈ps,D p q≠0 → E p q

def within (E : Edges) (l : List Box) : Edges :=
  fun p q => E p q ∧ p∈l ∧ q∈l

theorem connectedBound (n : ps.Nodup) (u : Linked ps E)
    (v : ∀p∈ps,∀q∈ps,E p q → E q p) :
    2*((ps.length:Int)-1)≤size ps E := by
  have nonneg (A : Edges) : 0≤size ps A := by
    rw [←zeroTot ps]
    apply minTot;intro _ _
    rw [←zeroTot ps]
    apply minTot;intro _ _
    exact (boundsTag _).1
  have grow (r : Nat) (s : r<ps.length) :
      ∃l : List Box,l.Nodup ∧ l⊆ps ∧ l.length=r+1 ∧ 2*(r:Int)≤size ps (within E l) := by
    induction r with
    | zero =>
      obtain ⟨p,m⟩ := List.exists_mem_of_ne_nil ps (List.length_pos_iff.mp s)
      exact ⟨[p],by simp,by simpa using m,rfl,by simpa using nonneg (within E [p])⟩
    | succ r ih =>
      obtain ⟨l,t,h,b,y⟩ := ih (by omega)
      have ex : ∃p∈ps,∃q∈ps,E p q ∧ p∈l ∧ q∉l := by
        apply Classical.byContradiction;intro no
        have step (p) (m : p∈ps) (q) (i : q∈ps) (x : E p q) : p∈l ↔ q∈l :=
          ⟨fun j => Classical.byContradiction fun a => no ⟨p,m,q,i,x,j,a⟩,
            fun j => Classical.byContradiction fun a => no ⟨q,i,p,m,v _ m _ i x,j,a⟩⟩
        obtain ⟨p,m⟩ := List.exists_mem_of_ne_nil l (by intro e;subst l;simp at b)
        have sub : ps⊆l := fun _ i => (u (·∈l) step _ (h m) _ i).mp m
        have := subsetLength n sub
        omega
      obtain ⟨p,m,q,i,x,j,a⟩ := ex
      refine ⟨q::l,List.nodup_cons.mpr ⟨a,t⟩,List.cons_subset.mpr ⟨i,h⟩,by simp [b],?_⟩
      have x1 : within E (q::l) p q := ⟨x,List.mem_cons_of_mem _ j,List.mem_cons_self⟩
      have x2 : within E (q::l) q p := ⟨v _ m _ i x,List.mem_cons_self,List.mem_cons_of_mem _ j⟩
      rw [decrease n m i (by grind) x1 x2]
      have le : size ps (within E l) ≤ size ps (cut (within E (q::l)) p q) := by
        apply sizeMono;intro o _ z _ t
        refine ⟨⟨t.1,List.mem_cons_of_mem _ t.2.1,List.mem_cons_of_mem _ t.2.2⟩,?_⟩
        obtain ⟨_,_,_⟩ := t; grind
      omega
  by_cases h : ps.length=0
  · have := nonneg E;omega
  obtain ⟨l,_,_,_,y⟩ := grow (ps.length-1) (by omega)
  have le : size ps (within E l) ≤ size ps E := sizeMono (fun _ _ _ _ h => h.1)
  omega

variable {D : Ink}
open Classical in
theorem Current.cutSum (h : Current ps D) (F : Box → Prop) :
    tot ps (fun x => tot ps (fun y =>
      (if _ : F x then D x y else 0) + (if _ : F y then D y x else 0)))=0 := by
  have z : tot ps (fun x => tot ps (fun y => if _ : F x then D x y else 0))=0 := by
    rw [←zeroTot ps]
    apply changeTot;intro x m
    by_cases k : F x
    · simp only [k,↓reduceDIte]
      exact h.law _ m
    simp [k,zeroTot]
  simp only [addTot]
  rw [z,swapTot ps ps (fun x y => if _ : F y then D y x else 0),z,Int.add_zero]

end Disk71

/- 2. Bridge -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Disk71
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}

variable {D : Ink}

/-- A circulation cannot use a bridge. -/
theorem Current.noBridge (h : Current ps D) (e : Carried ps E D)
    (dis : ∀p∈ps,∀q∈ps,E p q → p≠q) (n : ps.Nodup)
    (m : a∈ps) (i : b∈ps) (k : D a b≠0) (F : Box → Prop)
    (u : ∀p∈ps,∀q∈ps,cut E a b p q → (F p ↔ F q)) : F a ↔ F b := by
  classical
  have ne := dis _ m _ i (e _ m _ i k)
  apply Classical.byContradiction
  intro diff
  let c := if _ : F a then D a b else D b a
  have nc : c≠0 := by have := h.skew a b;unfold c;split <;> omega
  have row (x : Box) (m1 : x∈ps) (y : Box) (m2 : y∈ps) :
      (if _ : F x then D x y else 0) + (if _ : F y then D y x else 0) =
      c*tag (a=x ∧ b=y)+c*tag (b=x ∧ a=y) := by
    have flip := h.skew x y
    by_cases t : a=x ∧ b=y
    · obtain ⟨rfl,rfl⟩ := t
      rw [yes (And.intro rfl rfl),no (show ¬(b=a ∧ a=b) by grind),Int.mul_one,Int.mul_zero]
      unfold c;split <;> split <;> grind
    by_cases z : b=x ∧ a=y
    · obtain ⟨rfl,rfl⟩ := z
      rw [no t,yes (And.intro rfl rfl),Int.mul_one,Int.mul_zero]
      unfold c;split <;> split <;> grind
    rw [no t,no z,Int.mul_zero]
    by_cases l : D x y=0
    · split <;> split <;> omega
    have := u _ m1 _ m2 ⟨e _ m1 _ m2 l,by grind⟩
    split <;> split <;> grind
  have pull (l : List Box) (f : Box → Int) : tot l (fun x => c*f x) = c*tot l f := by
    induction l <;> simp_all only [consTot,nilTot,Int.mul_zero,Int.mul_add]
  have eq := h.cutSum F
  rw [changeTot (fun x m => changeTot (row x m))] at eq
  simp only [addTot,pull] at eq
  rw [eachPair ps n m i,eachPair ps n i m,Int.mul_one] at eq
  omega

theorem spineLinked (h : Complex s k ps c f) (r : Spine ps c f E) :
    Linked ps E := by
  intro F y
  have z : Corner ps c f (fun p _ => F p) := by
    intro _ _ _ _ _; exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩
  exact h.input.enlarged F (r.restore _ z y)

theorem spineVanish (h : Complex s k ps c f) (r : Spine ps c f E)
    (d : Current ps D) (e : Carried ps E D) (m : a∈ps) (i : b∈ps) : D a b=0 := by
  apply Classical.byContradiction;intro k
  have nd := h.input.placed.toDivision.nodup
  have dis (x) (m1 : x∈ps) (y) (m2 : y∈ps) (z : E x y) : x≠y :=
    (r.sub _ m1 _ m2 z).distinct
  have conn : Linked ps (cut E a b) := by
    intro F u
    apply spineLinked h r
    intro x m1 y m2 z
    have t := d.noBridge e dis nd m i k F u
    by_cases w : (x=a ∧ y=b) ∨ (x=b ∧ y=a)
    · grind
    exact u _ m1 _ m2 ⟨z,w⟩
  have ll := connectedBound nd conn (by
    intro x m1 y m2 z
    exact ⟨r.sym _ m1 _ m2 z.1,fun l => z.2 (Or.symm (l.imp And.symm And.symm))⟩)
  have a0 := e _ m _ i k
  have := decrease nd m i (dis _ m _ i a0) a0 (r.sym _ m _ i a0)
  have := r.count
  omega

#print axioms spineVanish
end Disk71

/- 3. Stroke -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Disk71
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}

noncomputable section

/-- A single directed step, with its reverse having coefficient minus one. -/
def edge (a b : Box) : Ink := fun x y =>
  tag (a=x ∧ b=y)-tag (b=x ∧ a=y)
def tri (a b d : Box) : Ink := fun x y =>
  edge a b x y + edge b d x y + edge d a x y

theorem edgeRev (a b x y : Box) : edge a b x y = -edge b a x y := by
  unfold edge;omega
theorem edgeFlip (a b x y : Box) : edge a b x y = -edge a b y x := by
  unfold edge
  rw [@And.comm (a=y) (b=x),@And.comm (b=y) (a=x)]
  omega
theorem edgeRow (n : ps.Nodup) (l : a∈ps) (r : b∈ps) (x : Box) :
    tot ps (edge a b x)=tag (a=x)-tag (b=x) := by
  have term (p q : Box) (m : q∈ps) :
      tot ps (fun y => tag (p=x ∧ q=y))=tag (p=x) := by
    by_cases t : p=x
    · simp only [t,true_and];rw [Net45.delta n,yes m,yes trivial]
    simp only [t,false_and,no not_false,zeroTot]
  unfold edge;rw [subTot,term _ _ r,term _ _ l]

theorem triCurrent (n : ps.Nodup) (l : a∈ps) (r : b∈ps) (m : d∈ps) :
    Current ps (tri a b d) := by
  constructor
  · intro p q
    unfold tri
    rw [edgeFlip a b p q,edgeFlip b d p q,edgeFlip d a p q]
    omega
  intro p _
  unfold tri
  rw [addTot,addTot,edgeRow n l r,edgeRow n r m,edgeRow n m l]
  omega

def flag (f : V → Box) (v : V) (b d : Box) : Ink := fun x y => tag (Uses f v b d x y)

theorem splitFlag (u : Slice ps f v b d) (x y : Box) :
    flag f v b d x y =
      tag (f v=x ∧ b=y)+tag (b=x ∧ d=y)+tag (d=x ∧ f v=y) := by
  have t := u.2.2.2.2.1
  have l := u.2.2.1
  have r := u.2.2.2.1
  unfold flag Uses
  rw [tagOr (by grind),tagOr (by grind)]
  simp only [eq_comm (a:=x),eq_comm (a:=y)]
  omega

theorem triFlag (u : Slice ps f v b d) (x y : Box) :
    tri (f v) b d x y=flag f v b d x y-flag f v b d y x := by
  rw [splitFlag u,splitFlag u]
  unfold tri edge
  rw [@And.comm (f v=y) (b=x),@And.comm (b=y) (d=x),@And.comm (d=y) (f v=x)]
  omega

theorem useRev (u : Slice ps f v b d) (h : Uses f v b d x y) :
    ¬ Uses f v b d y x := by
  have t := u.2.2.2.2.1
  have l := u.2.2.1
  have r := u.2.2.2.1
  unfold Uses at *; grind

theorem triYes (u : Slice ps f v b d) (h : Uses f v b d x y) :
    tri (f v) b d x y=1 := by
  rw [triFlag u,flag,flag,yes h,no (useRev u h),Int.sub_zero]

def trimmed (D : Ink) (a b d : Box) (n : Int) : Ink :=
  fun p q => D p q - n * tri a b d p q

theorem Current.trim {D : Ink} (h : Current ps D) (n : Int) (y : Current ps (tri a b d)) :
    Current ps (trimmed D a b d n) := by
  constructor
  · intro p q;unfold trimmed
    rw [h.skew p q,y.skew p q,Int.mul_neg];omega
  intro p m
  have mul (l : List Box) : tot l (fun q => n*tri a b d p q)=n*tot l (tri a b d p) := by
    induction l <;> simp_all only [consTot,nilTot,Int.mul_zero,Int.mul_add]
  unfold trimmed
  rw [subTot,mul,h.law _ m,y.law _ m];simp

end
end Disk71

/- 4. Weights -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Disk71
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}

variable {D W : Ink} {l r : Box}

def Over (c : Graph) (f : V → Box) (T : Pieces) : Edges :=
  fun p q => Runs c f T p q ∨ Runs c f T q p

/-- An integer label on each triangle, also written on its three directed sides.
Missing directed sides, including the exterior, have value zero. -/
structure Filling (ps : List Box) (c : Graph) (f : V → Box) (T : Pieces)
    (D W : Ink) : Prop where
  same : ∀v∈c.nodes,∀b d,T v b d → ∀p q,Uses f v b d p q → W p q=W b d
  blank : ∀p∈ps,∀q∈ps,¬Runs c f T p q → W p q=0
  jump : ∀p∈ps,∀q∈ps,W p q-W q p=D p q

def Full (ps : List Box) (c : Graph) (f : V → Box) (T : Pieces) :=
  ∀D,Current ps D → Carried ps (Over c f T) D → ∃W,Filling ps c f T D W

theorem sameFace (h : Complex s k ps c f)
    (i : v∈c.nodes) (j : w∈c.nodes) (x : Slice ps f v b d) (y : Slice ps f w l r)
    (u : Uses f v b d p q) (t : Uses f w l r p q) :
    v=w ∧ b=l ∧ d=r := by
  obtain ⟨m,n⟩ := corners h.input.centers i x u
  have eq := uniqueClaim (t:=some (v,b,d)) (u:=some (w,l,r)) h.input.placed
    h.input.centers m n ⟨i,x,u⟩ ⟨j,y,t⟩
  simpa only [Option.some.injEq,Prod.mk.injEq] using eq

theorem printed (h : Complex s k ps c f) (g : Inside ps c f T)
    (i : v∈c.nodes) (t : T v b d) (u : Uses f v b d p q) :
    ¬Runs c f (pop T v b d) p q := by
  rintro ⟨w,j,l,r,⟨z,ne⟩,z'⟩
  exact ne (sameFace h j i (g _ j _ _ z) (g _ i _ _ t) z' u)

theorem afterPop (t : T v b d) (i : v∈c.nodes) (p q : Box) :
    Runs c f T p q ↔ Uses f v b d p q ∨ Runs c f (pop T v b d) p q := by
  constructor
  · rintro ⟨w,j,l,r,z,u⟩
    by_cases eq : w=v ∧ l=b ∧ r=d
    · obtain ⟨rfl,rfl,rfl⟩ := eq; exact .inl u
    exact .inr ⟨w,j,l,r,⟨z,eq⟩,u⟩
  rintro (x|⟨w,j,l,r,z,u⟩)
  · exact ⟨v,i,b,d,t,x⟩
  exact ⟨_,j,_,_,z.1,u⟩

theorem peelWeight (h : Complex s k ps c f) (sh : Shell ps c f T E)
    (i : v∈c.nodes) (t : T v b d) (u : Uses f v b d p q)
    (cur : Current ps D) (cp : Carried ps E D) :
    Carried ps (cut E p q) (trimmed D (f v) b d (D p q)) := by
  have g := sh.inside _ i _ _ t
  intro x m y n z
  have base : E x y := by
    by_cases r : D x y≠0
    · exact cp x m y n r
    by_cases a : Uses f v b d x y
    · exact sh.guard _ _ ⟨v,i,b,d,t,a⟩
    by_cases a' : Uses f v b d y x
    · exact sh.sym _ n _ m (sh.guard _ _ ⟨v,i,b,d,t,a'⟩)
    simp only [trimmed,triFlag g,flag,no a,no a',Int.sub_self,Int.mul_zero,Int.sub_zero] at z
    exact (r z).elim
  refine ⟨base,?_⟩
  have triCur := triCurrent h.input.placed.toDivision.nodup (h.input.centers v i).1 g.1 g.2.1
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · apply z;rw [trimmed,triYes g u,Int.mul_one,Int.sub_self]
  apply z
  rw [trimmed,triCur.skew _ _,triYes g u,Int.mul_neg,Int.mul_one]
  have := cur.skew x y;omega

theorem restoreWeight (h : Complex s k ps c f) (g : Inside ps c f T)
    (i : v∈c.nodes) (t : T v b d) (n : Int)
    (wt : Filling ps c f (pop T v b d) (trimmed D (f v) b d n) W) :
    Filling ps c f T D (fun p q => W p q+n*flag f v b d p q) := by
  have tri0 := g _ i _ _ t
  have value (p q : Box) (u : Uses f v b d p q) :
      W p q+n*flag f v b d p q=n := by
    obtain ⟨m,l⟩ := corners h.input.centers i tri0 u
    rw [wt.blank _ m _ l (printed h g i t u),flag,yes u,Int.mul_one,Int.zero_add]
  constructor
  · intro w j l r z p q u
    by_cases eq : w=v ∧ l=b ∧ r=d
    · obtain ⟨rfl,rfl,rfl⟩ := eq
      rw [value _ _ u,value _ _ (.inr (.inl ⟨rfl,rfl⟩))]
    have off (x y : Box) (a : Uses f w l r x y) : ¬ Uses f v b d x y :=
      fun b => eq (sameFace h j i (g _ j _ _ z) tri0 a b)
    rw [flag,flag,no (off _ _ u),no (off _ _ (.inr (.inl ⟨rfl,rfl⟩))),
      wt.same _ j _ _ ⟨z,eq⟩ _ _ u]
  · intro x m y k bad
    rw [afterPop (f:=f) t i] at bad
    rw [flag,no (fun z => bad (.inl z)),wt.blank _ m _ k (fun z => bad (.inr z))]
    simp
  intro x m y k
  have eq := wt.jump _ m _ k
  rw [trimmed,triFlag tri0,Int.mul_sub] at eq
  omega

end Disk71

/- 5. Surject -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Disk71
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}

/-- Eliminate a single active side from the current at every step.
The exact Euler count makes the final connected graph a tree. -/
theorem fillAux (h : Complex s k ps c f) (n : Nat) :
    ∀{T E},Shell ps c f T E → amount ps c T≤(n:Int) →
    size ps E=2*((ps.length:Int)-1)+2*amount ps c T →
    ∀D,Current ps D → Carried ps E D → ∃W,Filling ps c f T D W := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T E sh l r D cur cp
    have a0 := h.input.placed
    have g := h.input.centers
    by_cases any : ∃v∈c.nodes,∃p∈ps,∃q∈ps,T v p q
    · obtain ⟨v,i,p,_,q,_,t⟩ := any
      obtain ⟨x,y,⟨w,b,o,u,r1,h1⟩,no⟩ := h.free T sh.inside _ i _ _ t
      have tr := sh.inside _ b _ _ r1
      obtain ⟨m,n0⟩ := corners g b tr h1
      have pos := sh.guard x y ⟨_,b,_,_,r1,h1⟩
      have dc := decrease a0.toDivision.nodup m n0 (sh.sub _ m _ n0 pos).distinct pos (sh.sym _ m _ n0 pos)
      have sc := reduceOne a0 b tr.1 tr.2.1 r1
      have nn := nonnegative ps c (pop T w o u)
      have sh' := Fan70.remove a0 g sh b r1 h1 no
      have cutD := peelWeight h sh b r1 h1 cur cp
      have trD := triCurrent a0.toDivision.nodup (g w b).1 tr.1 tr.2.1
      obtain ⟨W,s0⟩ := ih (n-1) (by omega) sh' (by omega) (by omega)
        _ (cur.trim (D x y) trD) cutD
      exact ⟨_,restoreWeight h sh.inside b r1 _ s0⟩
    have := noneLive any
    have tree : Spine ps c f E := ⟨sh.sub,sh.sym,sh.restore,by omega⟩
    refine ⟨fun _ _ => 0,fun _ _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,?_⟩
    intro p m q j
    rw [spineVanish h tree cur cp m j,Int.sub_zero]

theorem surfaceFull (h : Complex s k ps c f) : Full ps c f (Slice ps f) := by
  intro D cur cp
  have sh := initial h.input.placed h.input.centers
  have eq := h.characteristic
  apply fillAux h (amount ps c (Slice ps f)).toNat sh (by omega) (by omega) D cur
  intro x m y n t
  rcases cp _ m _ n t with z|z
  · exact sh.guard _ _ z
  exact (sh.guard _ _ z).flip

theorem dropFull (h : Complex s k ps c f) (g : Inside ps c f T) (t0 : Full ps c f T)
    (i : v∈c.nodes) (t : T v b d) (u : Uses f v b d p q) (op : ¬Runs c f T q p) :
    Full ps c f (pop T v b d) := by
  intro D cur cp
  have inc (x y : Box) (a : Runs c f (pop T v b d) x y) : Runs c f T x y :=
    (afterPop t i _ _).mpr (.inr a)
  obtain ⟨W,w⟩ := t0 D cur (fun x m y n z =>
    (cp _ m _ n z).imp (inc _ _) (inc _ _))
  obtain ⟨m,n⟩ := corners h.input.centers i (g _ i _ _ t) u
  have r : D p q=0 := by
    apply Classical.byContradiction;intro r
    exact (cp _ m _ n r).elim (printed h g i t u) (fun a => op (inc _ _ a))
  have blank : W b d=0 := by
    have eq := w.jump _ m _ n
    rw [w.same _ i _ _ t _ _ u,w.blank _ n _ m op,r] at eq;omega
  refine ⟨W,fun _ j _ _ z => w.same _ j _ _ z.1,?_,w.jump⟩
  intro x l y e bad
  by_cases a : Runs c f T x y
  · have use := ((afterPop t i x y).mp a).resolve_right bad
    exact (w.same _ i _ _ t _ _ use).trans blank
  exact w.blank _ l _ e a

#print axioms surfaceFull
#print axioms dropFull
end Disk71

/- 6. Paint -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Disk71
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}

variable {P : Edges} {D W : Ink}

noncomputable def net (c : Graph) (f : V → Box) (T : Pieces) : Ink :=
  fun x y => tag (Runs c f T x y) - tag (Runs c f T y x)

def pickSide (T : Pieces) (P : Edges) : Pieces :=
  fun v b d => T v b d ∧ P b d

/-- A color is constant on each triangle and agrees across every common edge. -/
structure Color (ps : List Box) (c : Graph) (f : V → Box) (T : Pieces)
    (P : Edges) : Prop where
  uniform : ∀v∈c.nodes,∀b d,T v b d → ∀p q,Uses f v b d p q → (P p q ↔ P b d)
  agrees : ∀p∈ps,∀q∈ps,Runs c f T p q → Runs c f T q p → (P p q ↔ P q p)

theorem Color.other (h : Color ps c f T P) : Color ps c f T (fun x y => ¬P x y) :=
  ⟨fun _ i _ _ t _ _ u => not_congr (h.uniform _ i _ _ t _ _ u),
    fun _ m _ n a b => not_congr (h.agrees _ m _ n a b)⟩

theorem Color.test (h : Color ps c f T P) (x y : Box) :
    Runs c f (pickSide T P) x y ↔ Runs c f T x y ∧ P x y := by
  constructor
  · rintro ⟨v,i,b,d,⟨t,r⟩,u⟩
    exact ⟨⟨_,i,_,_,t,u⟩,(h.uniform _ i _ _ t _ _ u).mpr r⟩
  rintro ⟨⟨v,i,b,d,t,u⟩,r⟩
  exact ⟨_,i,_,_,⟨t,(h.uniform _ i _ _ t _ _ u).mp r⟩,u⟩

theorem Color.balance (h : Color ps c f T P) (x y : Box) :
    net c f (pickSide T P) x y + net c f (pickSide T (fun b d => ¬P b d)) x y =
    net c f T x y := by
  have t (x y : Box) :
      tag (Runs c f T x y)=tag (Runs c f T x y ∧ P x y)+tag (Runs c f T x y ∧ ¬P x y) := by
    rw [← tagOr (by grind)]
    exact congrArg tag (propext (by grind))
  rw [net,net,net,h.test,h.test,h.other.test,h.other.test]
  have := t x y; have := t y x;omega

theorem pickCount (ps : List Box) (c : Graph) (T : Pieces) (P : Edges) :
    amount ps c (pickSide T P)+amount ps c (pickSide T (fun x y => ¬P x y))=amount ps c T := by
  unfold amount Fan70.size
  rw [←addTot]
  apply changeTot;intro v _
  rw [←addTot]
  apply changeTot;intro b _
  rw [←addTot]
  apply changeTot;intro d _
  unfold pickSide
  rw [←tagOr (by grind)]
  exact congrArg tag (propext (by grind))

theorem Color.full (h : Color ps c f T P) (u : Full ps c f T) :
    Full ps c f (pickSide T P) := by
  classical
  intro D cur cp
  obtain ⟨W,w⟩ := u D cur (by
    intro x m y n t
    rcases cp _ m _ n t with a|a
    · exact .inl ((h.test _ _).mp a).1
    exact .inr ((h.test _ _).mp a).1)
  let B : Ink := fun x y => if P x y then W x y else 0
  have off (x) (m : x∈ps) (y) (n : y∈ps) (e : ¬Runs c f (pickSide T P) x y) :
      B x y=0 := by
    unfold B
    split
    · rename_i o; exact w.blank _ m _ n (fun t => e ((h.test _ _).mpr ⟨t,o⟩))
    rfl
  have on (x) (m : x∈ps) (y) (n : y∈ps) (e : Runs c f (pickSide T P) x y) :
      B x y-B y x=D x y := by
    obtain ⟨t,a⟩ := (h.test _ _).mp e
    have k : B y x=W y x := by
      unfold B;split
      · rfl
      rename_i no
      exact (w.blank _ n _ m (fun o => no ((h.agrees _ m _ n t o).mp a))).symm
    rw [k]
    simpa only [B,if_pos a] using w.jump _ m _ n
  refine ⟨B,?_,off,?_⟩
  · intro v i b d z p q t
    simp only [B,if_pos z.2,if_pos ((h.uniform _ i _ _ z.1 _ _ t).mpr z.2),
      w.same _ i _ _ z.1 _ _ t]
  intro x m y n
  by_cases t : Runs c f (pickSide T P) x y
  · exact on _ m _ n t
  by_cases a : Runs c f (pickSide T P) y x
  · have := on _ n _ m a;have := cur.skew x y; omega
  rw [off _ m _ n t,off _ n _ m a,Int.sub_zero]
  exact Eq.symm (Classical.byContradiction fun z => (cp _ m _ n z).elim t a)

end Disk71

/- 7. Divide -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Disk71
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}

def Border (ps : List Box) (c : Graph) (f : V → Box) (T : Pieces) (A : Ink) :=
  ∀x∈ps,∀y∈ps,net c f T x y=A x y

theorem netPop (h : Complex s k ps c f) (g : Inside ps c f T)
    (i : v∈c.nodes) (t : T v b d) (x y : Box) :
    net c f T x y = net c f (pop T v b d) x y + tri (f v) b d x y := by
  have k (x y : Box) :
      tag (Runs c f T x y)=flag f v b d x y+tag (Runs c f (pop T v b d) x y) := by
    rw [afterPop t i,tagOr (fun u => printed h g i t u)];rfl
  rw [net,k x y,k y x,net,triFlag (g _ i _ _ t)]
  omega

theorem selectValue {D W : Ink} (u : Filling ps c f T D W)
    (h : Color ps c f T (fun p q => W p q≠0))
    (a : ∀x∈ps,∀y∈ps,D x y=0 ∨ net c f T x y=D x y) :
    Border ps c f (pickSide T (fun p q => W p q≠0)) D := by
  intro x m y n
  have d := u.jump _ m _ n
  have b := u.blank _ m _ n
  have b' := u.blank _ n _ m
  have eq := a _ m _ n
  unfold net at *
  rw [h.test,h.test]
  by_cases z : D x y=0
  · have t : W x y=W y x := by omega
    rw [t,z]
    by_cases k : W y x=0
    · simp only [k,ne_eq,not_true_eq_false,and_false,Int.sub_self]
    have o := Classical.byContradiction (fun l => k (b' l))
    have p := Classical.byContradiction (fun l => k (t.symm.trans (b l)))
    rw [yes ⟨p,k⟩,yes ⟨o,k⟩,Int.sub_self]
  have q := eq.resolve_left z
  by_cases k : Runs c f T x y
  · have no' : ¬Runs c f T y x := by
      intro hk;rw [yes k,yes hk] at q; omega
    have := b' no'
    have ne : W x y≠0 := by omega
    rw [yes ⟨k,ne⟩,no (fun t => no' t.1)]
    rwa [yes k,no no'] at q
  have := b k
  have ne : W y x≠0 := by omega
  have o := Classical.byContradiction (fun l => ne (b' l))
  rw [no (fun t => k t.1),yes ⟨o,ne⟩]
  rwa [no k,yes o] at q

/-- Two cycles with disjoint edge supports split the triangles into two
families. Their vertex sets may meet at a corner. -/
theorem separate {A B : Ink} (u : Full ps c f T) (a : Current ps A)
    (e : Border ps c f T (fun p q => A p q+B p q))
    (dis : ∀x∈ps,∀y∈ps,A x y≠0 → B x y=0) :
    ∃P,Color ps c f T P ∧ Border ps c f (pickSide T P) A ∧
      Border ps c f (pickSide T (fun p q => ¬P p q)) B := by
  have exactA (x) (m : x∈ps) (y) (n : y∈ps) (t : A x y≠0) :
      net c f T x y=A x y := by simpa only [dis _ m _ n t,Int.add_zero] using e _ m _ n
  obtain ⟨W,wt⟩ := u A a (by
    intro x m y n d
    apply Classical.byContradiction;intro bad
    have s0 := exactA _ m _ n d
    rw [net,no (fun l => bad (.inl l)),no (fun l => bad (.inr l))] at s0
    omega)
  have col : Color ps c f T (fun p q => W p q≠0) := by
    constructor
    · intro v i b d t p q y
      rw [wt.same _ i _ _ t _ _ y]
    intro x m y n l r
    have z : A x y=0 := by
      apply Classical.byContradiction;intro bad
      have t := exactA _ m _ n bad
      rw [net,yes l,yes r] at t;omega
    have := wt.jump _ m _ n
    rw [show W x y=W y x by omega]
  have u0 := selectValue wt col (fun x m y n => by by_cases u : A x y=0; exact .inl u; exact .inr (exactA x m y n u))
  refine ⟨_,col,u0,?_⟩
  intro x m y n
  have t := col.balance x y
  rw [u0 _ m _ n,e _ m _ n] at t
  exact Int.add_left_cancel t

#print axioms separate
end Disk71

/- 8. Paths -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Disk71
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}

variable {l r : List Box}

def path (a : Box) (l : List Box) (b : Box) := a::(l++[b])

noncomputable section
def track : Box → List Box → Box → Ink
  | a,[],b => edge a b
  | a,x::l,b => fun p q => edge a x p q + track x l b p q

def rim (a : Box) (l : List Box) (b : Box) : Ink :=
  fun p q => track a l b p q + edge b a p q

theorem rimNil (a b : Box) (p q : Box) : rim a [] b p q=0 := by
  rw [rim,track,edgeRev a b];omega

theorem chain (a x b : Box) (l r : List Box) (p q : Box) :
    track a (l++x::r) b p q = track a l x p q + track x r b p q := by
  induction l generalizing a with
  | nil => rw [List.nil_append,track,track]
  | cons y l ih => simp only [List.cons_append,track,ih,Int.add_assoc]

theorem expose (a b x : Box) (l : List Box) (p q : Box) :
    rim a l b p q = rim a (l++[b]) x p q + tri b a x p q := by
  rw [rim,rim,tri,chain,track,edgeRev x a,edgeRev x b];omega

theorem fork (a b x : Box) (l r : List Box) (p q : Box) :
    rim a (l++x::r) b p q = (rim a l x p q + rim x r b p q) + tri b a x p q := by
  rw [rim,rim,rim,tri,chain,edgeRev x a,edgeRev x b];omega

theorem edgeEnds (e : edge a b p q≠0) : (a=p ∧ b=q) ∨ (b=p ∧ a=q) := by
  unfold edge tag at e; split at e <;> split at e <;> grind

theorem trackEnds (e : track a l b p q≠0) : p∈path a l b ∧ q∈path a l b ∧ p≠q := by
  have diff (x y : Box) (u : edge x y p q≠0) : p≠q :=
    fun t => by subst q; have := edgeFlip x y p p;omega
  induction l generalizing a with
  | nil =>
    rw [track] at e
    have := edgeEnds e
    have := diff _ _ e
    simp only [path,List.nil_append,List.mem_cons,List.not_mem_nil]; grind
  | cons x l ih =>
    simp only [track] at e
    by_cases h : edge a x p q≠0
    · have := edgeEnds h
      have := diff _ _ h
      simp only [path,List.cons_append,List.mem_cons];grind
    have t := ih (a:=x) (by omega)
    simp only [path,List.cons_append,List.mem_cons] at t ⊢;grind

theorem rimEnds (e : rim a l b p q≠0) : p∈path a l b ∧ q∈path a l b ∧ p≠q := by
  rw [rim] at e
  by_cases h : track a l b p q≠0
  · exact trackEnds h
  have := edgeEnds (show edge b a p q≠0 by omega)
  have t := edgeFlip b a p q
  have ne : p≠q := by intro z;subst q;omega
  simp only [path,List.mem_cons,List.mem_append];grind

theorem rimRoot (nd : (path a l b).Nodup) (n : l≠[]) : rim a l b b a=1 := by
  cases l with
  | nil => contradiction
  | cons x l =>
    simp only [path,List.cons_append,List.nodup_cons,List.mem_append,List.mem_cons] at nd
    have k : track x l b b a=0 := by
      apply Classical.byContradiction;intro z
      have := (trackEnds z).2.1
      simp only [path,List.mem_cons,List.mem_append] at this;grind
    have y : edge a x b a=0 := by unfold edge tag;split <;> split <;> grind
    simp only [rim,track,k,y]
    unfold edge tag;split <;> split <;> grind

theorem trackSkew (a b : Box) (l : List Box) (p q : Box) :
    track a l b p q = -track a l b q p := by
  induction l generalizing a with
  | nil => exact edgeFlip a b p q
  | cons x l ih => simp only [track];rw [ih,edgeFlip a x p q];omega

theorem trackSum (n : ps.Nodup) (h : path a l b⊆ps) (p : Box) :
    tot ps (track a l b p)=tag (a=p)-tag (b=p) := by
  induction l generalizing a with
  | nil =>
    simp only [path,List.nil_append,List.cons_subset] at h
    exact edgeRow n h.1 h.2.1 _
  | cons x l ih =>
    rw [path,List.cons_append,List.cons_subset] at h
    rw [track,addTot,edgeRow n h.1 (h.2 List.mem_cons_self),ih h.2];omega

theorem rimCurrent (n : ps.Nodup) (h : path a l b⊆ps) : Current ps (rim a l b) := by
  constructor
  · intro p q;rw [rim,rim,trackSkew a b l p q,edgeFlip b a p q];omega
  intro p _
  unfold rim;rw [addTot,trackSum n h,edgeRow n (h (by simp [path])) (h (by simp [path]))]
  omega

end
end Disk71

/- 9. Border -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Disk71
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}

variable {l r : List Box}

structure Simple (ps : List Box) (a : Box) (l : List Box) (b : Box) : Prop where
  nd : (path a l b).Nodup
  sub : path a l b ⊆ ps

theorem Simple.front (h : Simple ps a l b) : a∈ps := h.sub (by simp [path])
theorem Simple.back (h : Simple ps a l b) : b∈ps := h.sub (by simp [path])

theorem asLeft (a b x : Box) (l r : List Box) :
    path a (l++x::r) b = path a l x ++ (r++[b]) := by simp [path]
theorem asRight (a b x : Box) (l r : List Box) :
    path a (l++x::r) b = (a::l) ++ path x r b := by simp [path]
theorem Simple.left (h : Simple ps a (l++x::r) b) : Simple ps a l x := by
  obtain ⟨nd,m⟩ := h
  rw [asLeft] at nd m
  exact ⟨(List.nodup_append.mp nd).1,fun _ t => m (List.mem_append_left _ t)⟩

theorem Simple.right (h : Simple ps a (l++x::r) b) : Simple ps x r b := by
  obtain ⟨nd,m⟩ := h
  rw [asRight] at nd m
  exact ⟨(List.nodup_append.mp nd).2.1,fun _ t => m (List.mem_append_right _ t)⟩

theorem Simple.meet (h : Simple ps a (l++x::r) b)
    (i : p∈path a l x) (j : p∈path x r b) : p=x := by
  have n := h.nd
  rw [asLeft] at n
  rcases List.mem_cons.mp j with y|y
  · exact y
  exact ((List.nodup_append.mp n).2.2 _ i _ y rfl).elim

theorem Simple.disjoint (h : Simple ps a (l++x::r) b) (t : rim a l x p q≠0) :
    rim x r b p q=0 := by
  apply Classical.byContradiction;intro t0
  obtain ⟨l1,l2,ne⟩ := rimEnds t
  obtain ⟨r1,r2,_⟩ := rimEnds t0
  exact ne ((h.meet l1 r1).trans (h.meet l2 r2).symm)

theorem extended (a b x : Box) (l : List Box) :
    path a (l++[b]) x = path a l b ++ [x] := by simp [path]

theorem Simple.add (h : Simple ps a l b) (n : x∉l) (o : x≠a) (z : x≠b) (m : x∈ps) :
    Simple ps a (l++[b]) x := by
  have k : x∉path a l b := by simp [path,o,z,n]
  constructor
  · rw [extended,List.nodup_append]
    exact ⟨h.nd,by simp,fun _ i _ j => by simp only [List.mem_singleton] at j;grind⟩
  rw [extended]
  intro u i
  rcases List.mem_append.mp i with w|w
  · exact h.sub w
  obtain rfl := List.mem_singleton.mp w
  exact m

structure Domain (ps : List Box) (c : Graph) (f : V → Box)
    (T : Pieces) (a : Box) (l : List Box) (b : Box) : Prop where
  good : Simple ps a l b
  inside : Inside ps c f T
  fill : Full ps c f T
  rimEq : Border ps c f T (rim a l b)

theorem Domain.exposed (h : Domain ps c f T a l b) (n : l≠[]) :
    Runs c f T b a ∧ ¬Runs c f T a b := by
  have t := h.rimEq _ h.good.back _ h.good.front
  rw [net,rimRoot h.good.nd n] at t
  unfold tag at t; split at t <;> split at t <;> grind

theorem Domain.empty (h : Complex s k ps c f) (d0 : Domain ps c f T a [] b)
    (i : v∈c.nodes) (t : T v x y) : False := by
  obtain ⟨p,q,u,v'⟩ := h.free T d0.inside _ i _ _ t
  obtain ⟨w,j,l,r,z,e⟩ := u
  obtain ⟨m,n⟩ := corners h.input.centers j (d0.inside _ j _ _ z) e
  have := d0.rimEq _ m _ n
  rw [rimNil,net,no v',yes (show Runs c f T p q from ⟨w,j,l,r,z,e⟩)] at this; omega

end Disk71

/- 10. Top -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Disk71
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}

variable {l r : List Box} {o u : Box}

def Rot (a b d x y z : Box) : Prop :=
  (x=a ∧ y=b ∧ z=d) ∨ (x=b ∧ y=d ∧ z=a) ∨ (x=d ∧ y=a ∧ z=b)

theorem Rot.refl (a b d : Box) : Rot a b d a b d := .inl ⟨rfl,rfl,rfl⟩
theorem Rot.back (h : Rot a b d x y z) : Rot x y z a b d := by
  unfold Rot at *;grind
theorem Rot.trans (h : Rot a b d x y z) (i : Rot x y z p q o) : Rot a b d p q o := by
  unfold Rot at *
  rcases h with h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;> grind

theorem Rot.sums (h : Rot a b d x y z) (p q : Box) :
    tri a b d p q=tri x y z p q := by
  rcases h with h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;> unfold tri <;> omega

theorem Rot.edge0 (h : Rot (f v) b d x y z) : Uses f v b d x y := by
  unfold Rot at h;unfold Uses;grind
theorem Rot.edge1 (h : Rot (f v) b d x y z) : Uses f v b d y z := by
  unfold Rot at h;unfold Uses;grind
theorem Rot.edge2 (h : Rot (f v) b d x y z) : Uses f v b d z x := by
  unfold Rot at h;unfold Uses;grind
theorem Rot.member (h : Rot a b d x y z) (p : Box) :
    p∈[a,b,d] ↔ p∈[x,y,z] := by
  rcases h with h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;> simp <;> grind

theorem thirdOf (u : Uses f v o p b a) : ∃x,Rot (f v) o p b a x := by
  rcases u with ⟨u,t⟩|⟨u,t⟩|⟨u,t⟩
  · exact ⟨_,.inl ⟨u,t,rfl⟩⟩
  · exact ⟨_,.inr (.inl ⟨u,t,rfl⟩)⟩
  exact ⟨_,.inr (.inr ⟨u,t,rfl⟩)⟩

/-- The root triangle and the properties needed by both branches. -/
structure Top (ps : List Box) (c : Graph) (f : V → Box) (T : Pieces)
    (a b x : Box) (v : V) (o u : Box) : Prop where
  site : v∈c.nodes
  here : T v o u
  order : Rot (f v) o u b a x
  mem : x∈ps
  first : x≠a
  last : x≠b
  inside : Inside ps c f (pop T v o u)
  fill : Full ps c f (pop T v o u)
  gone : ¬Runs c f (pop T v o u) b a ∧ ¬Runs c f (pop T v o u) a b
  less : amount ps c T = amount ps c (pop T v o u)+1

theorem takeTop (h : Complex s k ps c f) (z0 : Domain ps c f T a l b) (n : l≠[]) :
    ∃x v o u, Top ps c f T a b x v o u := by
  obtain ⟨⟨v,i,o,u,t,r0⟩,no⟩ := z0.exposed n
  have sl := z0.inside _ i _ _ t
  obtain ⟨x,j⟩ := thirdOf r0
  obtain ⟨_,m⟩ := corners h.input.centers i sl j.edge1
  have ne := sl.2.2.2.2.1
  have l1 := sl.2.2.1
  have l2 := sl.2.2.2.1
  refine ⟨x,v,o,u,i,t,j,m,?_,?_,fun _ q _ _ w => z0.inside _ q _ _ w.1,
    dropFull h z0.inside z0.fill i t r0 no,
    ⟨printed h z0.inside i t r0,fun w => no ((afterPop t i _ _).mpr (.inr w))⟩,
    reduceOne h.input.placed i sl.1 sl.2.1 t⟩
  all_goals unfold Rot at j;grind

theorem Top.inner (h : Complex s k ps c f) (dom : Domain ps c f T a l b)
    (t : Top ps c f T a b x v o u) (w : x∉l) :
    Domain ps c f (pop T v o u) a (l++[b]) x := by
  refine ⟨dom.good.add w t.first t.last t.mem,t.inside,t.fill,?_⟩
  intro p m q n
  have eq := netPop h dom.inside t.site t.here p q
  rw [dom.rimEq _ m _ n,expose a b x,t.order.sums] at eq
  omega

theorem Top.split (h : Complex s k ps c f) (dom : Domain ps c f T a (l++x::r) b)
    (t : Top ps c f T a b x v o u) :
    ∃P,Domain ps c f (pickSide (pop T v o u) P) a l x ∧
      Domain ps c f (pickSide (pop T v o u) (fun p q => ¬P p q)) x r b := by
  have e : Border ps c f (pop T v o u) (fun p q => rim a l x p q+rim x r b p q) := by
    intro p m q n
    have eq := netPop h dom.inside t.site t.here p q
    rw [dom.rimEq _ m _ n,fork,t.order.sums] at eq
    change _ = rim a l x p q + rim x r b p q
    omega
  obtain ⟨P,j,u1,u2⟩ := separate t.fill
    (rimCurrent h.input.placed.toDivision.nodup dom.good.left.sub) e
    (fun _ _ _ _ y => dom.good.disjoint y)
  exact ⟨P,⟨dom.good.left,fun _ i _ _ z => t.inside _ i _ _ z.1,j.full t.fill,u1⟩,
    ⟨dom.good.right,fun _ i _ _ z => t.inside _ i _ _ z.1,j.other.full t.fill,u2⟩⟩

#print axioms takeTop
#print axioms Top.inner
#print axioms Top.split
end Disk71

/- 11. Codes -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Disk71
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}
open Screen.Disk
variable {l r ys zs us ws : List Box} {o u : Box} {F G : Faces} {t : Face}

/-- Read a numbered face preserving cyclic orientation. -/
def Reads (ys : List Box) (t : Face) (a b d : Box) :=
  ∃x y z,ys[t.1]?=some x ∧ ys[t.2.1]?=some y ∧ ys[t.2.2]?=some z ∧ Rot a b d x y z


theorem Reads.vertex (h : Reads ys t a b d) (i : Nat) (x : Box)
    (m : i∈labels t) (n : ys[i]?=some x) : x∈[a,b,d] := by
  obtain ⟨p,q,z,r1,r2,r3,j⟩ := h
  rw [j.member]
  simp only [labels,List.mem_cons,List.not_mem_nil] at m ⊢
  grind

theorem Reads.includes (h : Reads ys t a b d) (x : Box) (m : x∈[a,b,d]) :
    ∃i∈labels t,ys[i]?=some x := by
  obtain ⟨p,q,z,r1,r2,r3,j⟩ := h
  rw [j.member] at m
  simp only [List.mem_cons,List.not_mem_nil] at m
  rcases m with e|e|e|e
  · exact ⟨t.1,by simp [labels],e.symm ▸ r1⟩
  · exact ⟨t.2.1,by simp [labels],e.symm ▸ r2⟩
  · exact ⟨t.2.2,by simp [labels],e.symm ▸ r3⟩
  contradiction

theorem Reads.vertices (h : Reads ys t a b d) (x : Box) (m : x∈[a,b,d]) :
    x∈ys := by
  obtain ⟨i,_,k⟩ := h.includes x m
  exact List.mem_iff_getElem?.mpr ⟨i,k⟩

/-- The two directions retain all actual triangles and forbid extra ones. -/
structure Copies (c : Graph) (f : V → Box) (T : Pieces) (ys : List Box) (F : Faces) : Prop where
  sound : ∀t∈F,∃v∈c.nodes,∃b d,T v b d ∧ Reads ys t (f v) b d
  all : ∀v∈c.nodes,∀b d,T v b d → ∃t∈F,Reads ys t (f v) b d

def Relabel (us ws : List Box) (g : Nat → Nat) :=
  ∀i x,us[i]?=some x → ws[g i]?=some x

theorem Copies.rename (h : Copies c f T us F)
    {g : Nat → Nat} (e : Relabel us ws g) :
    Copies c f T ws (F.map (Screen.Disk.rename g)) := by
  have turn (t : Face) (b d a : Box) (m : Reads us t b d a) :
      Reads ws (Screen.Disk.rename g t) b d a := by
    obtain ⟨x,y,z,i,j,k,r⟩ := m
    exact ⟨_,_,_,e _ _ i,e _ _ j,e _ _ k,r⟩
  constructor
  · intro t m
    obtain ⟨t,i,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,b,o,d,j,k⟩ := h.sound _ i
    exact ⟨_,b,_,_,j,turn _ _ _ _ k⟩
  intro v b o d j
  obtain ⟨t,i,k⟩ := h.all _ b _ _ j
  exact ⟨_,List.mem_map.mpr ⟨t,i,rfl⟩,turn _ _ _ _ k⟩

theorem Copies.append {P : Edges} (i : Copies c f (pickSide T P) ys F)
    (j : Copies c f (pickSide T (fun x y => ¬P x y)) ys G) :
    Copies c f T ys (F++G) := by
  constructor
  · intro t m
    rcases List.mem_append.mp m with l|r
    · obtain ⟨v,b,o,d,h,k⟩ := i.sound _ l
      exact ⟨_,b,_,_,h.1,k⟩
    obtain ⟨v,b,o,d,h,k⟩ := j.sound _ r
    exact ⟨_,b,_,_,h.1,k⟩
  intro v b o d h
  by_cases k : P o d
  · obtain ⟨t,m,w⟩ := i.all _ b _ _ ⟨h,k⟩
    exact ⟨t,List.mem_append_left _ m,w⟩
  obtain ⟨t,m,w⟩ := j.all _ b _ _ ⟨h,k⟩
  exact ⟨t,List.mem_append_right _ m,w⟩

theorem Copies.add (i : v∈c.nodes) (z0 : T v o u)
    (e : Reads ys t (f v) o u) (h : Copies c f (pop T v o u) ys F) :
    Copies c f T ys (t::F) := by
  constructor
  · intro q n
    rcases List.mem_cons.mp n with rfl|r
    · exact ⟨_,i,_,_,z0,e⟩
    obtain ⟨w,b,l,d,j,k⟩ := h.sound _ r
    exact ⟨_,b,_,_,j.1,k⟩
  intro w b l d j
  by_cases z : w=v ∧ l=o ∧ d=u
  · obtain ⟨rfl,rfl,rfl⟩ := z
    exact ⟨t,List.mem_cons_self,e⟩
  obtain ⟨s,m,k⟩ := h.all _ b _ _ ⟨j,z⟩
  exact ⟨s,List.mem_cons_of_mem _ m,k⟩

end Disk71

/- 12. Packing -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Disk71
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}
open Screen.Disk
variable {l r ys zs us ws : List Box} {o u : Box} {F G : Faces} {t : Face}


theorem leftMap (pre post ys zs : List Box) (r j : Nat)
    (a : pre.length=j+1) (b : (pre++post).length=r) :
    Relabel (pre++ys) ((pre++post)++(ys++zs)) (liftLeft r j) := by
  intro i x h
  by_cases u : i≤j
  · rw [liftLeft,if_pos u,List.getElem?_append_left (by simp only [List.length_append];omega),
      List.getElem?_append_left (by omega)]
    rwa [List.getElem?_append_left (by omega)] at h
  have n : i-pre.length<ys.length := by
    have := (List.getElem?_eq_some_iff.mp h).choose
    rw [List.length_append] at this
    omega
  rw [List.getElem?_append_right (by omega)] at h
  rw [liftLeft,if_neg u,List.getElem?_append_right (by omega),b,
    show r+i-j-1-r=i-pre.length by omega,List.getElem?_append_left n]
  exact h

theorem rightMap (pre post ys zs : List Box) (r j : Nat)
    (a : pre.length=j) (b : (pre++post).length=r) :
    Relabel (post++zs) ((pre++post)++(ys++zs)) (liftRight r j ys.length) := by
  intro i x h
  have k := b
  rw [List.length_append] at k
  by_cases u : i<r-j
  · rw [liftRight,if_pos u,List.getElem?_append_left (by omega),
      List.getElem?_append_right (by omega),show i+j-pre.length=i by omega]
    rwa [List.getElem?_append_left (by omega)] at h
  rw [liftRight,if_neg u,List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),show i+j+ys.length-(pre++post).length-ys.length=i-post.length by omega]
  rwa [List.getElem?_append_right (by omega)] at h

theorem headLabel (a b : Box) (l us : List Box) : (path a l b++us)[0]?=some a := rfl
theorem tailLabel (a b : Box) (l us : List Box) :
    (path a l b++us)[(path a l b).length-1]?=some b := by
  rw [List.getElem?_append_left (by simp [path])]
  simp only [path,List.length_cons,List.length_append,List.length_nil,Nat.add_sub_cancel,
    List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by omega),Nat.sub_self];rfl

theorem extraLabel (a b x : Box) (l us : List Box) :
    (path a l b++(x::us))[(path a l b).length]?=some x := by
  rw [List.getElem?_append_right (by omega),Nat.sub_self];rfl

theorem middleLabel (a b x : Box) (l r us : List Box) :
    (path a (l++x::r) b++us)[l.length+1]?=some x := by
  rw [asRight,List.getElem?_append_left (by simp [path]),List.getElem?_append_right
    (by simp),List.length_cons,Nat.sub_self]
  rfl

theorem combined (a b x : Box) {P : Edges}
    (s0 : Copies c f (pickSide T P) (path a l x ++ us) F)
    (s1 : Copies c f (pickSide T (fun p q => ¬P p q)) (path x r b ++ ws) G) :
    let B := path a (l++x::r) b
    let j := l.length+1
    Copies c f T (B++(us++ws)) ((F.map (rename (liftLeft B.length j)))++
      G.map (rename (liftRight B.length j us.length))) := by
  intro B j
  apply Copies.append (P:=P)
  · apply s0.rename
    conv => arg 2;arg 1;unfold B;rw [asLeft]
    exact leftMap _ _ _ _ _ _ (by simp [path,j]) (by unfold B;rw [asLeft])
  apply s1.rename
  conv => arg 2;arg 1;unfold B;rw [asRight]
  exact rightMap _ _ _ _ _ _ rfl (by unfold B;rw [asRight])

theorem avoids (h : Copies c f T (path a l b++us) F)
    (g : ¬Runs c f T b a ∧ ¬Runs c f T a b) (ne : a≠b) :
    free (path a l b).length F=true := by
  simp only [free,Bool.not_eq_eq_eq_not,Bool.not_true,List.any_eq_false]
  intro t m
  simp only [Bool.and_eq_true,List.contains_iff_mem]
  rintro ⟨i,j⟩
  obtain ⟨v,k,o,u,z,t0⟩ := h.sound _ m
  have aa := t0.vertex _ _ i (headLabel _ _ _ _)
  have bb := t0.vertex _ _ j (tailLabel _ _ _ _)
  have y : Uses f v o u b a ∨ Uses f v o u a b := by
    simp only [List.mem_cons,List.not_mem_nil] at aa bb
    unfold Uses;grind
  exact y.elim (fun p => g.1 ⟨_,k,_,_,z,p⟩) (fun p => g.2 ⟨_,k,_,_,z,p⟩)

end Disk71

/- 13. Certificate -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Disk71
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}
open Screen.Disk
variable {l r ys zs us ws : List Box} {o u : Box} {F G : Faces} {t : Face}


theorem peelLength {r g : Nat} (p : Peels r g F) : F.length+2=r+2*g := by
  induction p with
  | edge => rfl
  | inner _ _ _ _ h => simp only [List.length_cons];omega
  | split _ _ _ _ _ h k => simp only [join,List.length_cons,List.length_append,List.length_map];omega

structure Certificate (ps : List Box) (c : Graph) (f : V → Box) (T : Pieces)
    (B us : List Box) (F : Faces) : Prop where
  code : Peels B.length us.length F
  names : Copies c f T (B++us) F
  total : amount ps c T=(F.length:Int)

theorem two (h : Complex s k ps c f) (dm : Domain ps c f T a [] b) :
    Certificate ps c f T (path a [] b) [] [] := by
  have no : ∀v∈c.nodes,∀x y,¬ T v x y := fun _ i _ _ z => dm.empty h i z
  refine ⟨.edge,⟨by simp,fun _ i _ _ z => (no _ i _ _ z).elim⟩,?_⟩
  apply noneLive
  rintro ⟨v,i,x,_,y,_,z⟩
  exact no _ i _ _ z

theorem raiseCert (h : Simple ps a l b) (n : l≠[])
    (root : Top ps c f T a b x v o u)
    (sub : Certificate ps c f (pop T v o u) (path a (l++[b]) x) us F) :
    Certificate ps c f T (path a l b) (x::us)
      (((path a l b).length-1,0,(path a l b).length)::F) := by
  have sc := sub.names
  rw [extended,List.append_assoc,List.singleton_append] at sc
  have ne : a≠b := by
    have m := (List.nodup_cons.mp h.nd).1
    intro eq;subst b;apply m; simp
  have free0 := avoids sc root.gone ne
  refine ⟨.inner ?_ (by simp) ?_ free0,?_,?_⟩
  · have := List.length_pos_iff.mpr n
    simp only [path,List.length_cons,List.length_append,List.length_nil];omega
  · have z0 := sub.code
    rw [extended,List.length_append] at z0
    simpa using z0
  · exact Copies.add root.site root.here
      ⟨_,_,_,tailLabel _ _ _ _,headLabel _ _ _ _,extraLabel _ _ _ _ _,root.order⟩ sc
  rw [root.less,sub.total,List.length_cons];omega

theorem splitCert {P : Edges}
    (root : Top ps c f T a b x v o u)
    (lc : Certificate ps c f (pickSide (pop T v o u) P) (path a l x) us F)
    (rc : Certificate ps c f (pickSide (pop T v o u) (fun p q => ¬P p q)) (path x r b) ws G) :
    Certificate ps c f T (path a (l++x::r) b) (us++ws)
      (join (path a (l++x::r) b).length (l.length+1) us.length F G) := by
  refine ⟨.split (by omega) ?_ ?_ ?_ ?_,?_,?_⟩
  · simp only [path,List.length_cons,List.length_append,List.length_nil];omega
  · simp
  · have k := lc.code
    simpa [path] using k
  · have e : (path a (l++x::r) b).length-(l.length+1)=(path x r b).length := by
      rw [asRight,List.length_append,List.length_cons];omega
    rw [e,List.length_append,Nat.add_sub_cancel_left]
    exact rc.code
  · unfold join
    exact Copies.add root.site root.here
      ⟨_,_,_,tailLabel _ _ _ _,headLabel _ _ _ _,middleLabel _ _ _ _ _ _,root.order⟩
      (combined _ _ _ lc.names rc.names)
  rw [root.less,←pickCount ps c (pop T v o u) P,lc.total,rc.total]
  simp only [join,List.length_cons,List.length_append,List.length_map];omega

/-- Any simple boundary whose interior supports all circulations is enumerated.
No ordering of the internal vertices is prescribed. -/
theorem peel (h : Complex s k ps c f) (n : Nat) :
    ∀{T a l b},Domain ps c f T a l b → amount ps c T≤(n:Int) →
      ∃us F,Certificate ps c f T (path a l b) us F := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T a l b dm l0
    by_cases empty : l=[]
    · subst l;exact ⟨_,_,two h dm⟩
    obtain ⟨x,v,o,u,t⟩ := takeTop h dm empty
    have dec := t.less
    have nn := nonnegative ps c (pop T v o u)
    by_cases meet : x∈l
    · obtain ⟨l,r,rfl⟩ := List.append_of_mem meet
      obtain ⟨P,s1,s2⟩ := Top.split h dm t
      have eq := pickCount ps c (pop T v o u) P
      have n1 := nonnegative ps c (pickSide (pop T v o u) P)
      have n2 := nonnegative ps c (pickSide (pop T v o u) (fun p q => ¬P p q))
      obtain ⟨_,_,a1⟩ := ih (n-1) (by omega) s1 (by omega)
      obtain ⟨_,_,a2⟩ := ih (n-1) (by omega) s2 (by omega)
      exact ⟨_,_,splitCert t a1 a2⟩
    obtain ⟨_,_,a0⟩ := ih (n-1) (by omega) (Top.inner h dm t meet) (by omega)
    exact ⟨_,_,raiseCert dm.good empty t a0⟩

#print axioms peel
end Disk71

/- 14. Route -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Disk71
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}

variable {l r : List Box}

/-- Ordered along the inside, hence opposite to the exterior Next relation. -/
def route (s : Int) : Box → List Box → Box → Prop
  | a,[],b => Next s b a
  | a,x::l,b => Next s x a ∧ route s x l b

theorem prolong (h : route s a l b) (t : Next s x b) : route s a (l++[b]) x := by
  induction l generalizing a with
  | nil => exact ⟨h,t⟩
  | cons p l ih => exact ⟨h.1,ih h.2⟩

theorem earlier (h : route s a l b) (m : x∈l++[b]) :
    ∃p∈a::l,Next s x p := by
  induction l generalizing a with
  | nil =>
    have : x=b := by simpa using m
    subst x;exact ⟨a,List.mem_cons_self,h⟩
  | cons y l ih =>
    rcases List.mem_cons.mp m with eq|i
    · subst x; exact ⟨a,List.mem_cons_self,h.1⟩
    obtain ⟨p,k,r⟩ := ih h.2 i
    exact ⟨_,List.mem_cons_of_mem _ k,r⟩

theorem complement (h : Simple ps a l b) (m : x∈a::l) : x∈ps ∧ x≠b := by
  have k : path a l b=(a::l)++[b] := rfl
  have v := h.nd
  rw [k,List.nodup_append] at v
  exact ⟨h.sub (List.mem_append_left _ m),v.2.2 _ m _ List.mem_cons_self⟩

theorem extendRing (cy : Cycle s ps) (n : Nat) :
    ∀{a l b},Simple ps a l b → route s a l b → Outer s b →
      ps.length < (path a l b).length+n →
      ∃l b,Simple ps a l b ∧ route s a l b ∧ Next s a b := by
  induction n with
  | zero =>
    intro a l b h _ _ o
    have := subsetLength h.nd h.sub; omega
  | succ n ih =>
    intro a l b h p e len
    obtain ⟨x,m,t⟩ := cy.arrive b h.back e
    by_cases eq : x=a
    · subst x; exact ⟨_,_,h,p,t⟩
    have w : x∉l++[b] := by
      intro i
      obtain ⟨q,j,z⟩ := earlier p i
      obtain ⟨k,d⟩ := complement h j
      exact d (cy.forwards _ m _ k _ h.back z t)
    have h0 := h.add (x:=x) (fun z => w (List.mem_append_left _ z)) eq
      (fun u => w (List.mem_append_right _ (List.mem_singleton.mpr u))) m
    apply ih h0 (prolong p t) (cy.links _ m _ h.back t).1
    rw [extended,List.length_append];simp only [List.length_cons,List.length_nil];omega

structure Order (s : Int) (ps : List Box) (a : Box) (l : List Box) (b : Box) : Prop where
  good : Simple ps a l b
  steps : route s a l b
  last : Next s a b

theorem startAt (cy : Cycle s ps) (m : a∈ps) (x : Outer s a) :
    ∃l b,Order s ps a l b := by
  obtain ⟨b,n,y⟩ := cy.arrive _ m x
  obtain ⟨z,_,r⟩ := cy.links _ n _ m y
  have nd : Simple ps a [] b :=
    ⟨by simp [path,Ne.symm r.1],by simp [path,m,n]⟩
  obtain ⟨l,b,i,j,k⟩ := extendRing cy ps.length nd y z (by simp [path])
  exact ⟨_,_,i,j,k⟩

theorem Order.members (cy : Cycle s ps) (o : Order s ps a l b) (m : p∈ps) :
    p∈path a l b ↔ Outer s p := by
  have back (x) (i : x∈path a l b) : ∃y∈path a l b, Next s x y := by
    rcases List.mem_cons.mp i with i|i
    · subst x;exact ⟨b,by simp [path],o.last⟩
    obtain ⟨y,j,k⟩ := earlier o.steps i
    exact ⟨y,List.mem_append_left [b] j,k⟩
  constructor
  · intro i
    obtain ⟨q,j,t⟩ := back _ i
    exact (cy.links _ m _ (o.good.sub j) t).1
  intro i
  have u := (cy.links _ o.good.front _ o.good.back o.last).1
  have v := cy.connected _ o.good.front _ m u i
  clear m i
  induction v with
  | start => exact List.mem_cons_self
  | more _ t r e ih =>
    obtain ⟨y,j,k⟩ := back _ ih
    exact (cy.forwards _ t _ (o.good.sub j) _ r k e) ▸ j

theorem Order.count (cy : Cycle s ps) (n : ps.Nodup) (o : Order s ps a l b) :
    outerCount s ps=(path a l b).length := by
  rw [outerCount,←deltaSum (m:=path a l b) n (fun p => p) (fun _ i => o.good.sub i)]
  apply changeTot;intro x m
  rw [← Order.members cy o m]
  have t := Net45.delta o.good.nd x
  simpa only [eq_comm (a:=x)] using t.symm

end Disk71

/- 15. Start -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Disk71
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}

variable {l : List Box}

theorem singleStep (cy : Cycle s ps) (m : p∈ps)
    (i : a∈ps) (j : b∈ps) (t : Next s b a) (q : Box) :
    tag (q=b ∧ Next s q p) = tag (a=p ∧ b=q) := by
  apply congrArg tag;apply propext
  constructor
  · rintro ⟨rfl,z⟩
    exact ⟨cy.forwards _ j _ i _ m t z,rfl⟩
  rintro ⟨rfl,rfl⟩; exact ⟨rfl,t⟩

theorem stepPlus (cy : Cycle s ps) (m : p∈ps)
    (i : a∈ps) (j : b∈ps) (t : Next s b a) (k : b∉l) (q : Box) :
    tag (q∈b::l ∧ Next s q p) =
      tag (a=p ∧ b=q) + tag (q∈l ∧ Next s q p) := by
  rw [List.mem_cons,or_and_right,tagOr (by grind),singleStep cy m i j t]

theorem walkSum (cy : Cycle s ps) (m : p∈ps) (n : q∈ps)
    (h : Simple ps a l b) (u : route s a l b) :
    track a l b p q =
      tag (q∈l++[b] ∧ Next s q p)-tag (p∈l++[b] ∧ Next s p q) := by
  induction l generalizing a with
  | nil =>
    rw [track,edge,List.nil_append,List.mem_singleton,List.mem_singleton,
      singleStep cy m h.front h.back u,singleStep cy n h.front h.back u,@And.comm (a=q) (b=p)]
  | cons x l ih =>
    have r : Simple ps x l b :=
      ⟨(List.nodup_cons.mp h.nd).2,fun _ i => h.sub (List.mem_cons_of_mem _ i)⟩
    have i : x∉l++[b] := (List.nodup_cons.mp r.nd).1
    simp only [track,List.cons_append]
    rw [ih r u.2,stepPlus cy m h.front r.front u.1 i,stepPlus cy n h.front r.front u.1 i,
      edge,@And.comm (a=q) (x=p)]
    omega

theorem Order.rimValue (cy : Cycle s ps) (m : p∈ps) (n : q∈ps)
    (o : Order s ps a l b) : rim a l b p q=tag (Next s q p)-tag (Next s p q) := by
  have row (x) (i : x∈ps) (y) (j : y∈ps) :
      tag (Next s y x) = tag (b=x ∧ a=y) + tag (y∈l++[b] ∧ Next s y x) := by
    rw [←stepPlus cy i o.good.back o.good.front o.last (List.nodup_cons.mp o.good.nd).1]
    exact congrArg tag (propext ⟨fun u => ⟨(Order.members cy o j).mpr
      (cy.links _ j _ i u).1,u⟩,And.right⟩)
  rw [rim,walkSum cy m n o.good o.steps,edge,row p m q n,row q n p m,
    @And.comm (b=q) (a=p)];omega

theorem exposedNet (h : Complex s k ps c f) (m : p∈ps) (n : q∈ps) :
    net c f (Slice ps f) p q = tag (Next s q p)-tag (Next s p q) := by
  have j := h.input.placed
  have g := h.input.centers
  have row (x) (i : x∈ps) (y) (o : y∈ps) :
      tag (Adj c f x y)=tag (Next s x y)+tag (Runs c f (Slice ps f) x y) := by
    have apart : Next s x y → ¬Runs c f (Slice ps f) x y := by
      rintro a0 ⟨w,l,b,d,t,u⟩
      exact notOuter j i o l (wingOf j g l t u) a0
    rw [←tagOr apart]
    apply congrArg tag;apply propext;constructor
    · intro a0
      obtain ⟨z,c0⟩ := claimOf j i o a0
      rcases z with _|⟨v,b,d⟩
      · exact .inl c0
      exact .inr ⟨_,c0.1,_,_,c0.2⟩
    rintro (e|⟨v,l,b,d,t,u⟩)
    · exact claimAdj (t:=none) j g e
    exact claimAdj (t:=some (v,b,d)) j g ⟨l,t,u⟩
  have eq : Adj c f p q ↔ Adj c f q p := ⟨fun z => z.flip,fun z => z.flip⟩
  have i := row p m q n
  rw [eq,row q n p m] at i
  unfold net;omega

theorem beginDomain (h : Complex s k ps c f) (o : Order s ps a l b) :
    Domain ps c f (Slice ps f) a l b :=
  ⟨o.good,fun _ _ _ _ z => z,surfaceFull h,
    fun _ m _ n => (exposedNet h m n).trans (Order.rimValue h.input.ring m n o).symm⟩

#print axioms beginDomain
end Disk71

/- 16. Enumerate -/
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Weave Dual69 Fan70
namespace Disk71
set_option maxHeartbeats 2800000
variable {s : Int} {k : Nat} {ps : List Box} {c : Graph} {f : V → Box}
variable {a b d p q x y z : Box} {v w : V} {T U J : Pieces} {E : Edges}
open Screen.Disk
variable {l r ys zs us ws : List Box} {o u : Box} {F G : Faces} {t : Face}


theorem exactSize {α : Type} {L R : List α} (n : L.Nodup)
    (s : L ⊆ R) (h : L.length=R.length) : L.Perm R := by
  induction L generalizing R with
  | nil =>
    cases R with
    | nil => exact List.Perm.refl _
    | cons => simp at h
  | cons x l ih =>
    obtain ⟨r,t,rfl⟩ := List.append_of_mem (s List.mem_cons_self)
    refine (List.Perm.cons x (ih (List.nodup_cons.mp n).2 ?_ ?_)).trans List.perm_middle.symm
    · intro a i
      have := s (List.mem_cons_of_mem _ i)
      have ne := (List.nodup_cons.mp n).1
      simp only [List.mem_append,List.mem_cons] at this ⊢
      grind
    simp only [List.length_cons,List.length_append] at h ⊢
    omega

theorem existsFace (h : Complex s k ps c f) (m : p∈ps) (n : q∈ps)
    (x : Adj c f p q) :
    Runs c f (Slice ps f) p q ∨ Runs c f (Slice ps f) q p := by
  obtain ⟨t,u,_⟩ := (h.cover _ m _ n).mp x
  rcases t with _|⟨v,b,d⟩
  · exact .inr (reverseUsed h.input.placed m n u)
  exact .inl ⟨_,u.1,_,_,u.2⟩

theorem CoversTiles (j : 7≤k) (d0 : Dissection s k ps) (h : Complex s k ps c f)
    (z0 : Copies c f (Slice ps f) ys F) : ps⊆ys := by
  have both (x y : Box) (r0 : Runs c f (Slice ps f) x y) : x∈ys ∧ y∈ys := by
    obtain ⟨v,i,b,d,t,a⟩ := r0
    obtain ⟨_,_,u⟩ := z0.all _ i _ _ t
    unfold Uses at a
    constructor <;> apply u.vertices <;> simp <;> grind
  intro x m
  obtain ⟨y,n,t⟩ := hasNeighbor j d0 h.input.placed f m
  rcases existsFace h m n t with l|r
  · exact (both x y l).1
  exact (both y x r).2

/-- The boundary occupies the first r positions. Inner labels are the
remaining positions, in the order chosen by triangle removal. -/
structure Numbered (s : Int) (k : Nat) (ps : List Box) (c : Graph) (f : V → Box)
    (a : Box) (l : List Box) (b : Box) (us : List Box) (F : Faces) : Prop where
  origin : Order s ps a l b
  cert : Certificate ps c f (Slice ps f) (path a l b) us F
  perm : ps.Perm (path a l b++us)
  boundary : ((path a l b).length:Int)=c.r
  interior : (us.length:Int)=c.g
  size : (path a l b).length+us.length=k
  generated : F∈gen ((path a l b).length+2*us.length-2) (path a l b).length us.length

theorem numbered (j : 7≤k) (d0 : Dissection s k ps) (h : Complex s k ps c f)
    (m : a∈ps) (y : Outer s a) :
    ∃l b us F,Numbered s k ps c f a l b us F := by
  obtain ⟨l,b,o⟩ := startAt h.input.ring m y
  have ans := beginDomain h o
  obtain ⟨us,F,cf⟩ := peel h (amount ps c (Slice ps f)).toNat ans (by omega)
  have nd := h.input.placed.toDivision.nodup
  have r0 := (Order.count h.input.ring nd o).symm.trans h.input.boundary.1
  have nn := peelLength cf.code
  have e := h.total
  have ct := cf.total
  have K := d0.count
  have g0 := h.input.ranges.2.2.1
  have nr : (path a l b).length+us.length=k := by omega
  have eq : ps.length=(path a l b++us).length := by rw [List.length_append,nr,K]
  exact ⟨l,b,us,F,o,cf,exactSize nd (CoversTiles j d0 h cf.names) eq,r0,by omega,nr,
    Screen.Disk.enumerate.mpr cf.code⟩

theorem allStarts (j : Floor69.Range k) (d0 : Dissection s k ps) :
    ∃c f,Complex s k ps c f ∧
      ∀a∈ps,Outer s a → ∃l b us F,Numbered s k ps c f a l b us F := by
  obtain ⟨c,f,h⟩ := Fan70.extract j d0
  exact ⟨c,f,h,fun _ m y => numbered j.1 d0 h m y⟩

#print axioms allStarts
end Disk71
