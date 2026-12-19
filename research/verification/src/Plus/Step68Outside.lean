import Plus.Step68Colour
namespace Atoms68
open Classical
set_option maxHeartbeats 1200000
variable {T : Type} {R F G : Group T} {D B : Side T} {x y : T}

theorem uncovered {X : Side T} (a : ¬X x) (b : ¬X y) (u : ¬atom F x y) (i : T) :
    ∃ z, ¬X z ∧ ¬atom F i z := by
  by_cases p : atom F i x
  · exact ⟨y,b,fun t => u (p.symm.trans t)⟩
  exact ⟨x,a,p⟩

-- If the new side swallowed the old outside, shrink it to a smallest
-- receiver containing that outside. Delete a partial atom or a boundary
-- pair. The second excluded old atom supplies the fourth region.
theorem cannotCover (I : Inventory T) (law : Laws R) (g : Cluster R F)
    (r : R (hull F)) (d : R D) (m : F B) (c : Cross B D) :
    away (hull F) D := by
  apply byContradiction;intro no
  have u := (law.proper _ r).2
  have inc : rest (hull F) ⊑ₐ D := fun x a => byContradiction fun b => no ⟨x,a,b⟩
  let P : Group T := fun E => R E ∧ rest (hull F) ⊑ₐ E ∧ E ⊑ₐ D
  obtain ⟨X,⟨rX,oX,dX⟩,least⟩ := minimum I (P:=P) ⟨D,d,inc,.refl _⟩
  obtain ⟨x,bx,dx⟩ := c.2.1
  obtain ⟨y,by',dy⟩ := c.2.2.2
  have xy : ¬atom F x y := fun e => by' ((e B m).mp bx)
  have nx : ¬X x := fun v => dx (dX _ v)
  have ny : ¬X y := fun v => dy (dX _ v)
  have forbid (A) (a : R A) (k : A ⊑ₐ hull F) (h : hit X A) (v : gap A X)
      (w : away X A) : False := by
    obtain ⟨i,n⟩ := u
    have f := (law.uncross X A rX a
      ⟨h,⟨i,oX i n,fun p => n (k i p)⟩,v,w⟩).2.1
    have j := least (rem X A) ⟨f,fun t b => ⟨oX _ b,fun e => b (k t e)⟩,
      fun t b => dX t b.1⟩ (fun _ h => h.1)
    obtain ⟨t,b,e⟩ := h
    exact (j t b).2 e
  have wholeX : whole F X := by
    intro i j h e
    by_cases v : hull F i
    · exact byContradiction fun n =>
        forbid (atom F i) (receivesAtom I law g u v) (fun _ b => whole.hull F i _ v b)
          ⟨i,h,.refl _ _⟩ ⟨j,e,n⟩ (uncovered nx ny xy i)
    exact oX j (fun a => v (whole.hull F j i a e.symm))
  have extra : hit (hull F) X := by
    apply byContradiction;intro f
    have e := ext oX (fun i h v => f ⟨i,v,h⟩)
    exact law.opposed _ r (e.symm ▸ rX)
  obtain ⟨i,j,a,b,h,k,tr⟩ := connected I law g u (.refl _) r (whole.hull F) X wholeX
    ⟨extra,x,subHull m x bx,nx⟩
  obtain ⟨z,p,q⟩ := uncovered nx ny xy j
  exact forbid (pair F i j) tr
    (fun v l => l.elim (whole.hull F i v a) (whole.hull F j v b))
    ⟨i,h,.inl (.refl _ _)⟩ ⟨j,.inr (.refl _ _),k⟩
    ⟨z,p,fun l => l.elim (fun e => p (wholeX i z h e)) q⟩

theorem grow (I : Inventory T) (law : Laws R) (g : Cluster R F)
    (r : R (hull F)) (d : R D) (m : F B) (c : Cross B D) :
    R (hull (fun C => F C ∨ C=D)) := by
  have e : hull (fun C => F C ∨ C=D) = join (hull F) D := by
    apply ext
    · rintro i ⟨A,(a|a),v⟩
      · exact .inl ⟨A,a,v⟩
      subst A;exact .inr v
    rintro i (⟨A,a,v⟩|v)
    · exact ⟨A,.inl a,v⟩
    exact ⟨D,.inr rfl,v⟩
  rw [e]
  obtain ⟨x,f,h⟩ := c.1
  exact joinReceiver law r d ⟨x,subHull m x f,h⟩ (cannotCover I law g r d m c)

-- Maximise the union of a connected subfamily that is known to receive.
-- The subfamily itself need not be maximal under inclusion.
theorem receivesHull (I : Inventory T) (law : Laws R) (g : Cluster R F) :
    R (hull F) := by
  let P : Group T := fun S => R S ∧ ∃ G : Group T, G ⊑ₐ F ∧ Cluster R G ∧ hull G=S
  obtain ⟨A,m⟩ := g.start
  have first : P A := by
    refine ⟨g.members _ m,fun B => B=A,fun B e => e.symm ▸ m,single (g.members _ m),?_⟩
    exact ext (by rintro i ⟨B,rfl,t⟩;exact t) (fun i t => ⟨A,rfl,t⟩)
  obtain ⟨S,⟨r,G,sub,cl,e⟩,maxi⟩ := maximum I (P:=P) ⟨A,first⟩
  subst S
  let Q : Group T := fun D => ∃ H : Group T, H ⊑ₐ F ∧ Cluster R H ∧ hull H=hull G ∧ H D
  have step (B D) (_ : F B) (d : F D) (q : Q B) (c : Cross B D) : Q D := by
    obtain ⟨H,k,h,v,b⟩ := q
    let K : Group T := fun C => H C ∨ C=D
    have j : K ⊑ₐ F := by
      rintro C (n|n)
      · exact k _ n
      subst C;exact d
    have a : Cluster R K := adjoin h (g.members _ d) b c
    have w : R (hull K) := grow I law h (v.symm ▸ r) (g.members _ d) b c
    have incl : hull G ⊑ₐ hull K := by
      rw [←v]
      rintro i ⟨B,n,z⟩
      exact ⟨B,.inl n,z⟩
    have t := maxi (hull K) ⟨w,K,j,a,rfl⟩ incl
    exact ⟨K,j,a,ext t incl,.inr rfl⟩
  obtain ⟨B,b⟩ := cl.start
  have all := g.propagate Q B (sub B b) ⟨G,sub,cl,rfl,b⟩ step
  have v : hull F ⊑ₐ hull G := by
    rintro i ⟨D,d,f⟩
    obtain ⟨H,_,_,t,p⟩ := all D d
    rw [←t];exact ⟨D,p,f⟩
  have w : hull G ⊑ₐ hull F := by rintro i ⟨D,d,f⟩;exact ⟨D,sub D d,f⟩
  rw [ext v w];exact r
end Atoms68
