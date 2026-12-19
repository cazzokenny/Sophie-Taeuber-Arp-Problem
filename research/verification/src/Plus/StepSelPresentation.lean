import Plus.StepSelSplit
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {K R : Type} [Field K] [Domain K] [CommRing R]
namespace Pair
open Quad
variable (D : Pair K)
omit [Domain K] in
theorem expand (z : D.B) :
    z=D.k.f z.x.x+D.k.f z.x.y*D.X+(D.k.f z.y.x+D.k.f z.y.y*D.X)*D.Y := by
  have b (v : D.A) : (base ((base D.a).f D.b)).f v=D.k.f v.x+D.k.f v.y*D.X := by
    have h := congrArg (base ((base D.a).f D.b)).f (basis v)
    rw [Hom.add,Hom.mul] at h
    exact h
  have w := basis z
  rw [b z.x,b z.y] at w;exact w

omit [Domain K] in
theorem onBasis {g h : Hom D.B R} (k : ∀ z,g.f (D.k.f z)=h.f (D.k.f z))
    (u : g.f D.X=h.f D.X) (v : g.f D.Y=h.f D.Y) (z : D.B) : g.f z=h.f z := by
  rw [D.expand z];simp only [g.add,g.mul,h.add,h.mul,k,u,v]

theorem present (A : Torsor K R) {x y : R} (i : UnitV x) (j : UnitV y)
    (a : A.P.f x= -x) (b : A.Q.f x=x) (c : A.P.f y=y) (d : A.Q.f y= -y)
    (ex : x*x=A.k.f D.a) (ey : y*y=A.k.f D.b) : D.model.Iso A := by
  let h := lift A.k x ex
  have q : y*y=h.f ((base D.a).f D.b) := ey.trans (liftBase A.k ex D.b).symm
  let g := lift h y q
  have m (z : K) : g.f (D.k.f z)=A.k.f z :=
    (liftBase h q _).trans (liftBase A.k ex z)
  have r : g.f D.X=x := (liftBase h q _).trans (liftGen A.k ex)
  have s : g.f D.Y=y := liftGen h q
  have e (z : D.B) : g.f z=A.k.f z.x.x+A.k.f z.x.y*x+
      (A.k.f z.y.x+A.k.f z.y.y*x)*y := by
    conv => lhs; rw [D.expand z]
    simp only [g.add,g.mul,m,r,s]
  obtain ⟨p₁,p₂,q₁,q₂⟩ := D.facts
  refine ⟨g,⟨Hom.injOfZero ?_,?_⟩,m,?_,?_⟩
  · intro z l
    rw [e] at l
    obtain ⟨u,v,w,t⟩ := A.unique i j a b d l
    rw [D.expand z,u,v,w,t,D.k.zero];grind
  · intro v
    obtain ⟨l,n,u,w,t⟩ := A.span i j a b d v
    exact ⟨⟨⟨l,n⟩,⟨u,w⟩⟩,(e _).trans t⟩
  · apply D.onBasis (g:=g.after D.P) (h:=A.P.after g)
    · intro z;dsimp only [Hom.after];rw [D.pk,m,A.pk]
    · dsimp only [Hom.after];rw [p₁,g.neg,r,a]
    dsimp only [Hom.after];rw [p₂,s,c]
  apply D.onBasis (g:=g.after D.Q) (h:=A.Q.after g)
  · intro z;dsimp only [Hom.after];rw [D.qk,m,A.qk]
  · dsimp only [Hom.after];rw [q₁,r,b]
  dsimp only [Hom.after];rw [q₂,g.neg,s,d]
end Pair

namespace Torsor
theorem normal (A : Torsor K R) : ∃ D : Pair K,D.model.Iso A := by
  obtain ⟨x,a,b,i⟩ := A.first
  obtain ⟨y,c,d,j⟩ := A.second
  obtain ⟨l,g⟩ := A.fixed (x*x) (by rw [A.P.mul,a];grind) (by rw [A.Q.mul,b])
  obtain ⟨r,h⟩ := A.fixed (y*y) (by rw [A.P.mul,c]) (by rw [A.Q.mul,d];grind)
  have nz {u : R} {m : K} (k : UnitV u) (e : A.k.f m=u*u) : m≠0 := by
    intro w
    rw [w,A.k.zero] at e
    exact A.nontrivial (k.cancel (k.cancel (by grind)))
  let D : Pair K := ⟨l,r,nz i g,nz j h⟩
  exact ⟨D,D.present A i j a b c d g.symm h.symm⟩
#print axioms normal
end Torsor
end Sel05
