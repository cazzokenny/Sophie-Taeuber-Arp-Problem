import Plus.StepSelNatural
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


namespace Torsor
variable {K R S T : Type} [Field K] [Domain K] [CommRing R] [CommRing S] [CommRing T]
  {A : Torsor K R} {B : Torsor K S} {C : Torsor K T}

omit [Domain K] in
theorem Iso.rev (e : A.Iso B) : B.Iso A := by
  obtain ⟨g,h,k,p,q⟩ := e
  obtain ⟨j,l,r⟩ := Hom.back h
  refine ⟨j,⟨fun x y u => ?_,fun x => ⟨g.f x,l x⟩⟩,fun z => ?_,fun z => ?_,fun z => ?_⟩
  · exact (r x).symm.trans ((congrArg g.f u).trans (r y))
  · rw [←k,l]
  · apply h.1;rw [r,p,r]
  apply h.1;rw [r,q,r]

omit [Domain K] in
theorem Iso.chain (e : A.Iso B) (t : B.Iso C) : A.Iso C := by
  obtain ⟨g,h,k,p,q⟩ := e
  obtain ⟨j,l,r,u,v⟩ := t
  refine ⟨j.after g,⟨fun x y w => h.1 _ _ (l.1 _ _ w),?_⟩,fun z => ?_,fun z => ?_,fun z => ?_⟩
  · intro y;obtain ⟨a,rfl⟩ := l.2 y;obtain ⟨b,rfl⟩ := h.2 a;exact ⟨b,rfl⟩
  · dsimp only [Hom.after];rw [k,r]
  · dsimp only [Hom.after];rw [p,u]
  dsimp only [Hom.after];rw [q,v]

def Represents (A : Torsor K R) (u : H1 K) :=
  ∃ D : Pair K,D.model.Iso A ∧ cls D=u

theorem uniqueClass (A : Torsor K R) :
    ∃ u : H1 K,A.Represents u ∧ ∀ v,A.Represents v → v=u := by
  obtain ⟨D,w⟩ := A.normal
  refine ⟨cls D,⟨D,w,rfl⟩,?_⟩
  rintro y ⟨E,h,rfl⟩
  exact Quotient.sound (h.chain w.rev)

theorem sameClass {u v : H1 K} (a : A.Represents u) (b : B.Represents v) :
    u=v ↔ A.Iso B := by
  obtain ⟨D,p,rfl⟩ := a
  obtain ⟨E,q,rfl⟩ := b
  exact ⟨fun h => p.rev.chain ((show D.model.Iso E.model from Quotient.exact h).chain q),
    fun h => Quotient.sound (p.chain (h.chain q.rev))⟩
end Torsor
#print axioms Torsor.uniqueClass
#print axioms Torsor.sameClass
end Sel05
