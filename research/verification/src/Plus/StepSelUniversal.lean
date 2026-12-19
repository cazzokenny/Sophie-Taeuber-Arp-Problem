import Plus.StepSelCohomology
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {K R : Type} [Field K] [CommRing R]

namespace UnitV
theorem mul {x y : R} (h : UnitV x) (k : UnitV y) : UnitV (x*y) := by
  obtain ⟨a,u⟩ := h
  obtain ⟨b,v⟩ := k
  exact ⟨a*b,by grind⟩
theorem left {x y : R} (h : UnitV (x*y)) : UnitV x := by
  obtain ⟨a,u⟩ := h
  exact ⟨y*a,by grind⟩
theorem right {x y : R} (h : UnitV (x*y)) : UnitV y := by
  rw [show x*y=y*x by grind] at h
  exact h.left
theorem solve {x : R} (h : UnitV x) (z : R) : ∃ y,x*y=z := by
  obtain ⟨a,u⟩ := h;exact ⟨a*z,by grind⟩
theorem diff {x y : R} (h : UnitV (y*y-x*x)) : UnitV (x+y) := by
  rw [show y*y-x*x=(x+y)*(y-x) by grind] at h
  exact h.left
end UnitV

namespace Pair
open Quad
variable (D : Pair K) (f : Hom K R)
def Point (g : Hom D.B R) := ∀ x,g.f (D.k.f x)=f.f x

theorem eval (g : Hom D.B R) (h : D.Point f g) :
    g.f D.X*g.f D.X=f.f D.a ∧ g.f D.Y*g.f D.Y=f.f D.b :=
  ⟨by rw [←g.mul,D.XX,h],by rw [←g.mul,D.YY,h]⟩

theorem universal {x y : R} (a : x*x=f.f D.a) (b : y*y=f.f D.b) :
    ∃ g : Hom D.B R, D.Point f g ∧ g.f D.X=x ∧ g.f D.Y=y ∧
      ∀ h : Hom D.B R,D.Point f h → h.f D.X=x → h.f D.Y=y → ∀ z,h.f z=g.f z := by
  let l := lift f x a
  have q : y*y=l.f ((base D.a).f D.b) := b.trans (liftBase f a D.b).symm
  let g := lift l y q
  have e (z : K) : g.f (D.k.f z)=f.f z := (liftBase l q _).trans (liftBase f a z)
  have u : g.f D.X=x := (liftBase l q _).trans (liftGen f a)
  have v : g.f D.Y=y := liftGen l q
  exact ⟨g,e,u,v,fun h t i j => D.onBasis (fun z => (t z).trans (e z).symm)
    (i.trans u.symm) (j.trans v.symm)⟩

theorem automorphisms (g : Hom D.B R) (h : D.Point f g) :
    D.Point f (g.after D.P) ∧ D.Point f (g.after D.Q) ∧
    ((g.after D.P).f D.X,(g.after D.P).f D.Y)=(-g.f D.X,g.f D.Y) ∧
    ((g.after D.Q).f D.X,(g.after D.Q).f D.Y)=(g.f D.X,-g.f D.Y) := by
  obtain ⟨a,b,c,d⟩ := D.facts
  refine ⟨fun z => ?_,fun z => ?_,?_,?_⟩ <;>
    dsimp only [Hom.after] <;> simp only [a,b,c,d,D.pk,D.qk,g.neg,h _]
end Pair
end Sel05
