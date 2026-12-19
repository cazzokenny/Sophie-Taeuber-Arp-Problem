import Plus.StepSelBiquad
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {K R S : Type} [Field K] [Domain K] [CommRing R] [CommRing S]
namespace Torsor
variable (A : Torsor K R)

theorem disjoint (P : Hom R R) {x u v : R} (i : UnitV (2:R)) (t : UnitV x)
    (a : P.f x= -x) (b : P.f u=u) (c : P.f v=v) (e : u+v*x=0) : u=0 ∧ v=0 := by
  have h := congrArg P.f e
  rw [P.add,P.mul,a,b,c,P.zero] at h
  have w : u=0 := i.twice (by grind)
  exact ⟨w,t.cancel (by grind)⟩

theorem decompose (P : Hom R R) {x : R} (i : UnitV (2:R)) (t : UnitV x)
    (a : P.f x= -x) (pp : ∀ z,P.f (P.f z)=z) (v : R) :
    ∃ u w,P.f u=u ∧ P.f w=w ∧ u+w*x=v := by
  obtain ⟨j,h⟩ := (show UnitV (2:R) from i)
  obtain ⟨k,g⟩ := (show UnitV x from t)
  let u := j*(v+P.f v)
  let w := j*k*(v-P.f v)
  have e : 2*u=v+P.f v := by unfold u;grind
  have f : 2*(w*x)=v-P.f v := by unfold w;grind
  have m : P.f 2=2 := by rw [show (2:R)=1+1 by grind,P.add,P.one]
  refine ⟨u,w,i.cancel ?_,t.cancel (i.cancel ?_),i.cancel ?_⟩
  · have := congrArg P.f e
    rw [P.mul,P.add,m,pp] at this;grind
  · have := congrArg P.f f
    rw [P.mul,P.mul,P.sub,m,a,pp] at this;grind
  grind

theorem span {x y : R} (i : UnitV x) (j : UnitV y)
    (a : A.P.f x= -x) (b : A.Q.f x=x) (d : A.Q.f y= -y)
    (v : R) : ∃ l m r s,A.k.f l+A.k.f m*x+(A.k.f r+A.k.f s*x)*y=v := by
  have t := twoUnit A.k
  have cut (u : R) (q : A.Q.f u=u) : ∃ l m,A.k.f l+A.k.f m*x=u := by
    obtain ⟨r,s,k,h,e⟩ := decompose A.P t i a A.pp u
    have z := congrArg A.Q.f e
    rw [A.Q.add,A.Q.mul,b,q] at z
    have w := disjoint A.P (u:=A.Q.f r-r) (v:=A.Q.f s-s) t i a
      (by rw [A.P.sub,A.pq,k]) (by rw [A.P.sub,A.pq,h]) (by grind)
    obtain ⟨l,rfl⟩ := A.fixed r k (by grind)
    obtain ⟨m,rfl⟩ := A.fixed s h (by grind)
    exact ⟨l,m,e⟩
  obtain ⟨r,s,k,h,e⟩ := decompose A.Q t j d A.qq v
  obtain ⟨l,m,rfl⟩ := cut r k
  obtain ⟨u,w,rfl⟩ := cut s h
  exact ⟨l,m,u,w,e⟩

theorem unique {x y : R} (i : UnitV x) (j : UnitV y)
    (a : A.P.f x= -x) (b : A.Q.f x=x) (d : A.Q.f y= -y)
    {l m r s : K} (e : A.k.f l+A.k.f m*x+(A.k.f r+A.k.f s*x)*y=0) :
    l=0 ∧ m=0 ∧ r=0 ∧ s=0 := by
  have t := twoUnit A.k
  have z := disjoint A.Q t j d (by rw [A.Q.add,A.Q.mul,b,A.qk,A.qk])
    (by rw [A.Q.add,A.Q.mul,b,A.qk,A.qk]) e
  have cut (u v : K) (w : A.k.f u+A.k.f v*x=0) : u=0 ∧ v=0 := by
    have h := disjoint A.P t i a (A.pk u) (A.pk v) w
    exact ⟨A.inj _ _ (h.1.trans A.k.zero.symm),A.inj _ _ (h.2.trans A.k.zero.symm)⟩
  exact ⟨(cut _ _ z.1).1,(cut _ _ z.1).2,cut _ _ z.2⟩

def Iso (A : Torsor K R) (C : Torsor K S) :=
  ∃ g : Hom R S,g.Bij ∧ (∀ z,g.f (A.k.f z)=C.k.f z) ∧
    (∀ z,g.f (A.P.f z)=C.P.f (g.f z)) ∧ (∀ z,g.f (A.Q.f z)=C.Q.f (g.f z))

end Torsor
end Sel05
