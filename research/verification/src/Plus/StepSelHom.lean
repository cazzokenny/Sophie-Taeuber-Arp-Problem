import Plus.StepSelClasses
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


structure Hom (R S : Type) [CommRing R] [CommRing S] where
  f : R → S
  add : ∀ x y, f (x+y)=f x+f y
  mul : ∀ x y, f (x*y)=f x*f y
  one : f 1=1

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
namespace Hom
theorem zero (g : Hom R S) : g.f 0=0 := by
  have h := g.add 0 0
  rw [show (0:R)+0=0 by grind] at h;grind

theorem neg (g : Hom R S) (x : R) : g.f (-x)= -g.f x := by
  have h := g.add x (-x)
  rw [show x+ -x=0 by grind,g.zero] at h;grind

theorem sub (g : Hom R S) (x y : R) : g.f (x-y)=g.f x-g.f y := by
  rw [show x-y=x+ -y by grind,g.add,g.neg];grind

def ident (R : Type) [CommRing R] : Hom R R :=
  ⟨id,fun _ _ => rfl,fun _ _ => rfl,rfl⟩

def after (g : Hom S T) (h : Hom R S) : Hom R T where
  f x := g.f (h.f x)
  add x y := by rw [h.add,g.add]
  mul x y := by rw [h.mul,g.mul]
  one := by rw [h.one,g.one]

def Bij (g : Hom R S) :=
  (∀ x y,g.f x=g.f y → x=y) ∧ ∀ y,∃ x,g.f x=y

theorem back {g : Hom R S} (h : g.Bij) :
    ∃ u : Hom S R, (∀ x,u.f (g.f x)=x) ∧ (∀ y,g.f (u.f y)=y) := by
  let t y := Classical.choose (h.2 y)
  have e (y) : g.f (t y)=y := Classical.choose_spec (h.2 y)
  refine ⟨⟨t,?_,?_,?_⟩,fun x => h.1 _ _ (e _),e⟩
  · intro x y;apply h.1;rw [g.add,e,e,e]
  · intro x y;apply h.1;rw [g.mul,e,e,e]
  apply h.1;rw [e,g.one]

theorem injOfZero {g : Hom R S} (h : ∀ x,g.f x=0 → x=0) : ∀ x y,g.f x=g.f y → x=y := by
  intro x y e
  have := h (x-y) (by rw [g.sub,e];grind)
  grind
end Hom

def UnitV (x : R) := ∃ y,x*y=1

theorem UnitV.cancel {x y z : R} (u : UnitV x) (h : x*y=x*z) : y=z := by
  obtain ⟨w,k⟩ := u
  calc
    y = w*(x*y) := by grind
    _ = w*(x*z) := by rw [h]
    _ = z := by grind

theorem UnitV.twice {x : R} (u : UnitV (2:R)) (h : x+x=0) : x=0 :=
  u.cancel (by grind)

theorem Hom.unit (g : Hom R S) {x : R} (h : UnitV x) : UnitV (g.f x) := by
  obtain ⟨y,e⟩ := h
  exact ⟨g.f y,by rw [←g.mul,e,g.one]⟩

theorem twoUnit {K : Type} [Field K] [Domain K] (g : Hom K R) : UnitV (2:R) := by
  have h := g.unit (x:=2) (solveK (twoNZ K) 1)
  rw [show (2:K)=1+1 by grind,g.add,g.one,show (1:R)+1=2 by grind] at h;exact h
end Sel05
