import Plus.Step68Set
namespace Atoms68
open Classical
set_option maxHeartbeats 1000000
variable {T : Type} {R F : Group T} {S B A : Side T} {x y : T}

theorem single (a : R A) : Cluster R (fun B => B=A) := by
  refine ⟨fun B e => e.symm ▸ a,⟨A,rfl⟩,?_⟩
  intro P B b h _ C c
  subst B;subst C;exact h

theorem adjoin (g : Cluster R F) (b : R B) (m : F A) (e : Cross A B) :
    Cluster R (fun C => F C ∨ C=B) := by
  refine ⟨?_,⟨B,.inr rfl⟩,?_⟩
  · rintro C (c|rfl)
    · exact g.members _ c
    exact b
  intro P C c h step
  have w (H K) (a : F H) (d : F K) := step H K (.inl a) (.inl d)
  have k : P A := by
    rcases c with c|rfl
    · exact g.propagate P C c h w _ m
    exact step _ A (.inr rfl) (.inl m) h e.flip
  rintro D (d|rfl)
  · exact g.propagate P A m k w _ d
  exact step A _ (.inl m) (.inr rfl) k e

theorem outBoth (u : ∃ x, ¬hull F x) (p : A ⊑ₐ hull F) (q : B ⊑ₐ hull F) :
    away A B := by
  obtain ⟨x,h⟩ := u
  exact ⟨x,fun a => h (p x a),fun b => h (q x b)⟩

theorem fullMember (g : Cluster R F) (m : F A) (all : hull F ⊑ₐ A) :
    ∀ B, F B → B=A := by
  apply g.propagate (fun B => B=A) A m rfl
  intro U V _ n e w
  obtain ⟨x,v,k⟩ := w.2.2.1
  subst U
  exact False.elim (k (all x (subHull n x v)))

theorem propagateInside (g : Cluster R F) (u : ∃ x, ¬hull F x)
    (p : S ⊑ₐ hull F) (q : ¬∃ D, F D ∧ Cross S D)
    (m : F A) (k : A ⊑ₐ S) : hull F ⊑ₐ S := by
  have h : ∀ B, F B → B ⊑ₐ S := by
    apply g.propagate (fun B => B ⊑ₐ S) A m k
    intro U V _ n d w
    rcases orGap V S with e|e
    · exact e
    obtain ⟨x,a,b⟩ := w.1
    obtain ⟨y,c,f⟩ := w.2.1
    exact False.elim (q ⟨V,n,⟨x,d x a,b⟩,⟨y,d y c,f⟩,e,outBoth u p (subHull n)⟩)
  rintro x ⟨B,b,z⟩
  exact h B b x z

def many (F : Group T) (S : Side T) := ∃ x y, S x ∧ S y ∧ ¬atom F x y

theorem distinguished (k : many F S) : ∃ A, F A ∧ mixed S A := by
  obtain ⟨x,y,p,q,d⟩ := k
  obtain ⟨B,m,f⟩ := atom.ne d
  by_cases a : B x
  · exact ⟨B,m,⟨x,p,a⟩,⟨y,q,by grind⟩⟩
  exact ⟨B,m,⟨y,q,by grind⟩,x,p,a⟩

theorem crossTest (g : Cluster R F) (u : ∃ x, ¬hull F x)
    (p : S ⊑ₐ hull F) (k : many F S) (z : gap (hull F) S) :
    ∃ D, F D ∧ Cross S D := by
  apply byContradiction;intro q
  obtain ⟨A,m,h,t⟩ := distinguished k
  rcases orGap A S with e|e
  · obtain ⟨x,i,j⟩ := z
    exact j (propagateInside g u p q m e x i)
  exact q ⟨A,m,h,t,e,outBoth u p (subHull m)⟩

theorem splitReceiver (law : Laws R) (g : Cluster R F) (u : ∃ x, ¬hull F x)
    (p : S ⊑ₐ hull F) (h : R S) (s : whole F S) (k : many F S) (z : gap (hull F) S) :
    ∃ A, F A ∧ Cross S A ∧ R (meet S A) ∧ R (rem S A) ∧
      whole F (meet S A) ∧ whole F (rem S A) := by
  obtain ⟨A,m,c⟩ := crossTest g u p k z
  have t := law.uncross S A h (g.members A m) c
  exact ⟨A,m,c,t.1,t.2.1,s.meet (.member m),s.rem (.member m)⟩

theorem receivesAtom (I : Inventory T) (law : Laws R) (g : Cluster R F)
    (u : ∃ x, ¬hull F x) (v : hull F x) : R (atom F x) := by
  obtain ⟨A,m,a⟩ := v
  let P : Group T := fun S => R S ∧ whole F S ∧ S x ∧ S ⊑ₐ A
  obtain ⟨S,⟨r,s,t,d⟩,k⟩ := minimum I (P:=P)
    ⟨A,g.members _ m,.member m,a,.refl A⟩
  have e : S=atom F x := by
    refine ext ?_ (fun y h => s x y t h)
    intro y b
    apply byContradiction;intro h
    have w : many F S := ⟨x,y,t,b,h⟩
    rcases orGap (hull F) S with f|f
    · have q := fullMember g m (f.trans d)
      apply h;intro U j;rw [q U j];exact ⟨fun _ => d _ b,fun _ => a⟩
    obtain ⟨B,_,c,r₁,r₂,s₁,s₂⟩ := splitReceiver law g u (d.trans (subHull m)) r s w f
    by_cases l : B x
    · have e := k (meet S B) ⟨r₁,s₁,⟨t,l⟩,fun i j => d i j.1⟩ (fun _ j => j.1)
      obtain ⟨i,j,n⟩ := c.2.1
      exact n (e i j).2
    have e := k (rem S B) ⟨r₂,s₂,⟨t,l⟩,fun i j => d i j.1⟩ (fun _ j => j.1)
    obtain ⟨i,j,n⟩ := c.1
    exact (e i j).2 n
  rw [←e];exact r
end Atoms68
