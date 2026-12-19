import Plus.Step68Atoms
namespace Atoms68
open Classical
set_option maxHeartbeats 1200000
variable {T : Type} {R F : Group T} {S B A X : Side T} {x y : T}

def Mono (B A : Side T) := ∀ i j, A i → A j → (B i ↔ B j)
def MinimalMix (R F : Group T) (X B : Side T) :=
  R X ∧ whole F X ∧ mixed X B ∧
  ∀ D, R D → whole F D → D ⊑ₐ X → gap X D → Mono B D

theorem mono (m : ¬mixed A B) : Mono B A := by
  intro i j a b
  exact ⟨fun e => byContradiction fun f => m ⟨⟨i,a,e⟩,j,b,f⟩,
         fun e => byContradiction fun f => m ⟨⟨j,b,e⟩,i,a,f⟩⟩

theorem minimize (I : Inventory T) (p : R S) (s : whole F S) (c : mixed S B) :
    ∃ X, X ⊑ₐ S ∧ MinimalMix R F X B := by
  let P : Group T := fun D => R D ∧ whole F D ∧ mixed D B ∧ D ⊑ₐ S
  obtain ⟨X,⟨r,k,b,t⟩,least⟩ := minimum I (P:=P) ⟨S,p,s,c,.refl S⟩
  refine ⟨X,t,r,k,b,?_⟩
  rintro D h w d ⟨i,f,g⟩
  exact mono fun v => g (least D ⟨h,w,v,d.trans t⟩ d i f)

theorem minimalSplit (law : Laws R) (g : Cluster R F)
    (q : MinimalMix R F X B) (m : F A) (e : Cross X A)
    (h : X x) (k : X y) (v : A x) (w : ¬A y) (f : B x ↔ B y) : False := by
  have d := law.uncross X A q.1 (g.members _ m) e
  have a := q.2.2.2 (meet X A) d.1 (q.2.1.meet (.member m)) (fun _ z => z.1)
    ⟨y,k,fun l => w l.2⟩
  have b := q.2.2.2 (rem X A) d.2.1 (q.2.1.rem (.member m)) (fun _ z => z.1)
    ⟨x,h,fun l => l.2 v⟩
  have all (i) (t : X i) : B i ↔ B x := by
    by_cases u : A i
    · exact a i x ⟨t,u⟩ ⟨h,v⟩
    exact (b i y ⟨t,u⟩ ⟨k,w⟩).trans f.symm
  obtain ⟨⟨i,l,j⟩,o,r,s⟩ := q.2.2.1
  exact s ((all o r).mpr ((all i l).mp j))

-- No member can distinguish two equally coloured points of X.
-- If it is contained in X, the same containment and colour propagate
-- along every crossing edge, which contradicts having both colours.
theorem noDistinction (law : Laws R) (g : Cluster R F) (u : ∃ i, ¬hull F i)
    (q : MinimalMix R F X B) (p : X ⊑ₐ hull F) (m : F A)
    (h : X x) (k : X y) (v : A x) (w : ¬A y) (f : B x ↔ B y) : False := by
  have contain {D} (d : F D) {i j} (a : X i) (b : X j)
      (c : D i) (e : ¬D j) (z : B i ↔ B j) : D ⊑ₐ X := by
    rcases orGap D X with t|t
    · exact t
    exact False.elim (minimalSplit law g q d
      ⟨⟨i,a,c⟩,⟨j,b,e⟩,t,outBoth u p (subHull d)⟩ a b c e z)
  let P : Group T := fun D => D ⊑ₐ X ∧ ∀ i, D i → (B i ↔ B x)
  have start : P A := by
    have z := contain m h k v w f
    have col := q.2.2.2 A (g.members _ m) (.member m) z ⟨y,k,w⟩
    exact ⟨z,fun i a => col i x a v⟩
  have step (D E) (_ : F D) (d : F E) (a : P D) (b : Cross D E) : P E := by
    obtain ⟨i,l,r⟩ := b.1
    obtain ⟨j,c,n⟩ := b.2.1
    have z := contain d (a.1 _ l) (a.1 _ c) r n ((a.2 i l).trans (a.2 j c).symm)
    have col := q.2.2.2 E (g.members _ d) (.member d) z ⟨j,a.1 _ c,n⟩
    exact ⟨z,fun e t => (col e i t r).trans (a.2 i l)⟩
  have same (i) (a : X i) : B i ↔ B x := by
    obtain ⟨D,d,r⟩ := p i a
    exact (g.propagate P A m start step D d).2 i r
  obtain ⟨⟨i,l,j⟩,o,r,s⟩ := q.2.2.1
  exact s ((same o r).mpr ((same i l).mp j))

theorem sameAtom (law : Laws R) (g : Cluster R F) (u : ∃ i, ¬hull F i)
    (q : MinimalMix R F X B) (p : X ⊑ₐ hull F)
    (h : X x) (k : X y) (f : B x ↔ B y) : atom F x y := by
  intro A m
  exact ⟨fun v => byContradiction fun w => noDistinction law g u q p m h k v w f,
    fun v => byContradiction fun w => noDistinction law g u q p m k h v w f.symm⟩

theorem connected (I : Inventory T) (law : Laws R) (g : Cluster R F)
    (u : ∃ i, ¬hull F i) (p : S ⊑ₐ hull F) (r : R S) (s : whole F S) :
    Connected R F S := by
  intro B _ c
  obtain ⟨X,z,q⟩ := minimize I r s c
  obtain ⟨⟨x,h,v⟩,y,k,w⟩ := q.2.2.1
  refine ⟨x,y,z _ h,z _ k,v,w,?_⟩
  have e : X=pair F x y := by
    apply ext
    · intro i a
      by_cases d : B i
      · exact .inl (sameAtom law g u q (z.trans p) h a (by grind))
      exact .inr (sameAtom law g u q (z.trans p) k a (by grind))
    intro i a
    rcases a with d|d
    · exact q.2.1 x i h d
    exact q.2.1 y i k d
  rw [←e];exact q.1

theorem joinReceiver (law : Laws R) (a : R A) (b : R B) (h : hit A B) (u : away A B) :
    R (join A B) := by
  rcases orGap A B with f|f
  · have e : join A B=B := ext (fun i v => v.elim (f i) id) (fun _ v => .inr v)
    rw [e];exact b
  rcases orGap B A with t|t
  · have e : join A B=A := ext (fun i v => v.elim id (t i)) (fun _ v => .inl v)
    rw [e];exact a
  exact (law.uncross A B a b ⟨h,f,t,u⟩).2.2.2

theorem receives (I : Inventory T) (law : Laws R) (g : Cluster R F)
    (u : ∃ i, ¬hull F i) (p : S ⊑ₐ hull F) (d : ∃ x, S x) (s : whole F S)
    (c : Connected R F S) : R S := by
  obtain ⟨x,h⟩ := d
  let P : Group T := fun D => R D ∧ whole F D ∧ D ⊑ₐ S ∧ D x
  have m := receivesAtom I law g u (p _ h)
  obtain ⟨A,⟨a,k,z,v⟩,largest⟩ := maximum I (P:=P)
    ⟨atom F x,m,whole.atom _ _,fun i t => s x i h t,.refl _ _⟩
  rcases orGap S A with w|w
  · rw [ext w z];exact a
  obtain ⟨i,j,t,f,b,n,r⟩ := c A k ⟨⟨x,h,v⟩,w⟩
  have sub : pair F i j ⊑ₐ S := fun y l => l.elim (s i y t) (s j y f)
  have grow := joinReceiver law a r ⟨i,b,.inl (.refl _ _)⟩
    (outBoth u (z.trans p) (sub.trans p))
  have e := largest (join A (pair F i j))
    ⟨grow,k.join (whole.pair _ _ _),fun y l => l.elim (z y) (sub y),.inl v⟩ (fun _ l => .inl l)
  exact False.elim (n (e j (.inr (.inr (.refl _ _)))))
end Atoms68
