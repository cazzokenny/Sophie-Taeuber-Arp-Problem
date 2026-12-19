import Plus.StepSelPresentation
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {K R : Type} [Field K] [Domain K] [CommRing R]

theorem Torsor.ratio (A : Torsor K R) {x y : R} {a b : K} (h : UnitV x)
    (l : b≠0) (u : x*x=A.k.f a) (v : y*y=A.k.f b)
    (p : A.P.f x*A.P.f y=x*y) (q : A.Q.f x*A.Q.f y=x*y) : Same a b := by
  obtain ⟨m,t⟩ := A.fixed (x*y) ((A.P.mul _ _).trans p) ((A.Q.mul _ _).trans q)
  have k : a≠0 := by
    intro g;rw [g,A.k.zero] at u
    exact A.nontrivial (h.cancel (h.cancel (by grind)))
  obtain ⟨s,r⟩ := solveK k m
  have g : x*A.k.f s=y := by
    apply h.cancel
    have w := congrArg A.k.f r
    rw [A.k.mul,←u,t] at w;grind
  have e : a*(s*s)=b := by
    apply A.inj; rw [A.k.mul,A.k.mul,←u,←v,←g];grind
  exact ⟨s,by intro z;apply l;rw [←e,z];grind,e⟩

omit [Domain K] in
theorem Torsor.scale (A : Torsor K R) {x : R} {a b : K} (u : UnitV x)
    (e : x*x=A.k.f a) (s : Same a b) :
    ∃ y,UnitV y ∧ y*y=A.k.f b ∧ (A.P.f x=x → A.P.f y=y) ∧
      (A.P.f x= -x → A.P.f y= -y) ∧ (A.Q.f x=x → A.Q.f y=y) ∧
      (A.Q.f x= -x → A.Q.f y= -y) := by
  obtain ⟨c,k,rfl⟩ := s
  obtain ⟨r,v⟩ := u
  obtain ⟨z,g⟩ := A.k.unit (x:=c) (solveK k 1)
  refine ⟨x*A.k.f c,⟨r*z,by grind⟩,by rw [A.k.mul,A.k.mul,←e];grind,?_,?_,?_,?_⟩
  · intro t;rw [A.P.mul,A.pk,t]
  · intro t;rw [A.P.mul,A.pk,t];grind
  · intro t;rw [A.Q.mul,A.qk,t]
  intro t;rw [A.Q.mul,A.qk,t];grind

namespace Pair
variable {D E : Pair K}

theorem isoIff : D.model.Iso E.model ↔ Same D.a E.a ∧ Same D.b E.b := by
  obtain ⟨d₁,d₂,d₃,d₄⟩ := D.facts
  obtain ⟨e₁,e₂,e₃,e₄⟩ := E.facts
  have u := E.rootUnit E.left E.XX
  have v := E.rootUnit E.right E.YY
  constructor
  · rintro ⟨g,_,k,p,q⟩
    change ∀ z,g.f (D.k.f z)=E.k.f z at k
    change ∀ z,g.f (D.P.f z)=E.P.f (g.f z) at p
    change ∀ z,g.f (D.Q.f z)=E.Q.f (g.f z) at q
    constructor
    · apply Same.rev
      refine E.model.ratio (y:=g.f D.X) u D.left E.XX ?_ ?_ ?_
      · rw [←g.mul,D.XX,k];rfl
      · change E.P.f _*E.P.f _=_
        rw [←p,e₁,d₁,g.neg];grind
      change E.Q.f _*E.Q.f _=_
      rw [←q,e₃,d₃]
    apply Same.rev
    refine E.model.ratio (y:=g.f D.Y) v D.right E.YY ?_ ?_ ?_
    · rw [←g.mul,D.YY,k];rfl
    · change E.P.f _*E.P.f _=_
      rw [←p,e₂,d₂]
    change E.Q.f _*E.Q.f _=_
    rw [←q,e₄,d₄,g.neg];grind
  rintro ⟨a,b⟩
  obtain ⟨x,i,r,_,l,m,_⟩ := E.model.scale u E.XX a.rev
  obtain ⟨y,j,s,n,_,_,o⟩ := E.model.scale v E.YY b.rev
  exact D.present E.model i j (l e₁) (m e₃) (n e₂) (o e₄) r s

def isos (K : Type) [Field K] [Domain K] : Setoid (Pair K) where
  r D E := D.model.Iso E.model
  iseqv := {
    refl := fun _ => isoIff.mpr ⟨Same.refl _,Same.refl _⟩
    symm := fun h => isoIff.mpr ⟨(isoIff.mp h).1.rev,(isoIff.mp h).2.rev⟩
    trans := fun h k => isoIff.mpr ⟨(isoIff.mp h).1.chain (isoIff.mp k).1,
      (isoIff.mp h).2.chain (isoIff.mp k).2⟩ }
end Pair

/-- Torsor definition of degree one cohomology for the marked Klein four group.
    Torsor.normal proves this is a small presentation of all Galois objects. -/
abbrev H1 (K : Type) [Field K] [Domain K] := Quotient (Pair.isos K)

def cls (D : Pair K) : H1 K := Quotient.mk _ D

theorem eqClass {D E : Pair K} : cls D=cls E ↔ Same D.a E.a ∧ Same D.b E.b :=
  ⟨fun h => Pair.isoIff.mp (Quotient.exact h), fun h => Quotient.sound (Pair.isoIff.mpr h)⟩
#print axioms eqClass
end Sel05
