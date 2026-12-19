import Plus.Step68Outside
namespace Atoms68
open Classical
set_option maxHeartbeats 1000000
variable {T : Type} {R F : Group T} {A B S : Side T}

structure Component (R F : Group T) : Prop extends Cluster R F where
  plural : ∃ A B, F A ∧ F B ∧ A≠B
  maximal : ∀ A B, F A → R B → Cross A B → F B

theorem neighbour (g : Component R F) (m : F A) : ∃ B, F B ∧ Cross A B := by
  apply byContradiction;intro q
  obtain ⟨D,E,d,e,h⟩ := g.plural
  have u : ∀ B, F B → B=A := by
    apply g.propagate (fun B => B=A) A m rfl
    rintro C B _ b rfl c;exact False.elim (q ⟨B,b,c⟩)
  exact h ((u _ d).trans (u _ e).symm)

theorem three (g : Component R F) :
    ∃ x y z, hull F x ∧ hull F y ∧ hull F z ∧
      ¬atom F x y ∧ ¬atom F y z ∧ ¬atom F x z := by
  obtain ⟨A,a⟩ := g.start
  obtain ⟨B,b,⟨y,u,v⟩,⟨x,p,q⟩,⟨z,t,w⟩,_⟩ := neighbour g a
  exact ⟨x,y,z,subHull a _ p,subHull a _ u,subHull b _ t,fun e => q ((e B b).mpr v),
    fun e => w ((e A a).mp u),fun e => w ((e A a).mp p)⟩

def span (F : Group T) (S : Side T) :=
  S ⊑ₐ hull F ∧ whole F S ∧ many F S ∧ gap (hull F) S

theorem spans (g : Component R F) (a : F S) : span F S := by
  obtain ⟨B,b,⟨y,u,v⟩,⟨x,p,q⟩,⟨z,t,w⟩,_⟩ := neighbour g a
  exact ⟨subHull a,.member a,⟨x,y,p,u,fun e => q ((e B b).mpr v)⟩,z,subHull b _ t,w⟩

theorem classification (I : Inventory T) (law : Laws R) (g : Component R F) (S : Side T) :
    F S ↔ span F S ∧ Connected R F S := by
  have c := g.toCluster
  have u := (law.proper _ (receivesHull I law c)).2
  constructor
  · intro a
    exact ⟨spans g a,connected I law c u (subHull a) (g.members _ a) (.member a)⟩
  rintro ⟨⟨p,s,m,z⟩,w⟩
  obtain ⟨B,b,k⟩ := crossTest c u p m z
  obtain ⟨x,y,h,_,_⟩ := m
  exact g.maximal _ _ b (receives I law c u p ⟨x,h⟩ s w) k.flip

def sender (R : Group T) (S : Side T) := R (rest S) ∧ ¬R S
def strong (R : Group T) (S : Side T) := ∀ A, R A → ¬Cross S A

-- A part is a membership class. Taking x outside the union also
-- recovers the unique outside part.
theorem strongPart (g : Component R F) (x : T) : strong R (atom F x) := by
  intro A r c
  have outside (y) (n : ¬atom F x y) : ∃ B, F B ∧ ¬(B x ↔ B y) := atom.ne n
  have split (B) (b : F B) : ¬Cross A B := by
    intro e
    have a := g.maximal B A b r e.flip
    obtain ⟨⟨i,t,h⟩,⟨j,v,w⟩,_⟩ := c
    exact w (((t.symm.trans v) A a).mp h)
  obtain ⟨⟨i,vi,hi⟩,⟨j,vj,hj⟩,⟨y,ay,ny⟩,z,nz,az⟩ := c
  let P : Group T := fun B => ∀ t, ¬(B x ↔ B t) → A t
  have spread (B) (b : F B) (t : T) (at' : A t) (d : ¬(B x ↔ B t)) : P B := by
    intro u w
    apply byContradiction;intro n
    have e := vi B b;have f := vj B b
    apply split B b
    by_cases v : B x
    · exact ⟨⟨i,hi,by grind⟩,⟨t,at',by grind⟩,⟨j,by grind,hj⟩,u,n,by grind⟩
    exact ⟨⟨t,at',by grind⟩,⟨i,hi,by grind⟩,⟨u,by grind,n⟩,j,hj,by grind⟩
  obtain ⟨B,b,d⟩ := outside y ny
  have step (U V) (_ : F U) (v : F V) (p : P U) (k : Cross U V) : P V := by
    obtain ⟨⟨a,h,f⟩,⟨e,l,m⟩,⟨o,s,t⟩,w,q,r⟩ := k
    have : ∃ i, ¬(U x ↔ U i) ∧ ¬(V x ↔ V i) := by
      by_cases u : U x <;> by_cases z : V x
      · exact ⟨w,by grind⟩
      · exact ⟨o,by grind⟩
      · exact ⟨e,by grind⟩
      exact ⟨a,by grind⟩
    obtain ⟨t,a,h⟩ := this
    exact spread V v t (p t a) h
  obtain ⟨C,d',e⟩ := outside z nz
  exact az (g.propagate P B b (spread B b y ay d) step C d' z e)

theorem outer {x : T} (n : ¬hull F x) : atom F x=rest (hull F) := by
  refine ext ?_ ?_
  · rintro i a ⟨B,b,t⟩
    exact n ⟨B,b,(a B b).mpr t⟩
  intro i a B b
  exact ⟨fun p => False.elim (n ⟨B,b,p⟩),fun p => False.elim (a ⟨B,b,p⟩)⟩

structure Decomposition (R F : Group T) : Prop where
  nonempty : ∃ x, ¬hull F x
  outside : sender R (rest (hull F))
  parts : ∀ x, hull F x → R (atom F x)
  unsplit : ∀ x, strong R (atom F x)
  atLeastThree : ∃ x y z, hull F x ∧ hull F y ∧ hull F z ∧
    ¬atom F x y ∧ ¬atom F y z ∧ ¬atom F x z
  graph : Connected R F (hull F)
  sides : ∀ S, F S ↔ span F S ∧ Connected R F S

theorem decompose (I : Inventory T) (law : Laws R) (g : Component R F) : Decomposition R F := by
  have h := receivesHull I law g.toCluster
  have u := (law.proper _ h).2
  refine ⟨u,⟨?_,law.opposed _ h⟩,fun _ v => receivesAtom I law g.toCluster u v,
    strongPart g,three g,connected I law g.toCluster u (.refl _) h (.hull _),
    classification I law g⟩
  have e : rest (rest (hull F))=hull F := by funext x;simp [rest]
  rw [e];exact h
end Atoms68
