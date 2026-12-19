import Plus.StepSelRecords
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


structure Curve (K : Type) [Field K] where
  A : K
  B : K
  smooth : Smooth A B

structure FinitePt {K : Type} [Field K] (E : Curve K) where
  X : K
  Y : K
  onCurve : On E.A E.B X Y

variable {K R : Type} [Field K] [Domain K] [CommRing R] {E : Curve K}

theorem unitNZ {x : K} (h : UnitV x) : x≠0 := by
  obtain ⟨v,e⟩ := h;intro w;apply oneNZ K;grind

omit [Domain K] in
theorem Curve.extend (E : Curve K) (i : Hom K R) : Smooth (i.f E.A) (i.f E.B) :=
  ⟨i.unit E.smooth.1,i.unit E.smooth.2.1,by rw [←i.sub];exact i.unit E.smooth.2.2⟩

namespace FinitePt
variable (v : FinitePt E)
open scoped Classical
noncomputable def mode : Branch :=
  if v.X=0 then .left else if v.X+E.A=0 then .middle else .ordinary

omit [Domain K] in
theorem chosen : v.mode.valid E.A v.X := by
  unfold mode
  split
  · assumption
  split
  · assumption
  rename_i x y
  exact ⟨solveK x 1,solveK y 1⟩

noncomputable def tags : Pair K :=
  ⟨v.mode.a E.A E.B v.X,v.mode.b E.A E.B v.X,
   unitNZ (Branch.units v.chosen E.smooth).1,unitNZ (Branch.units v.chosen E.smooth).2⟩

omit [Domain K] in
theorem extendMode (i : Hom K R) : v.mode.valid (i.f E.A) (i.f v.X) := by
  have h := v.chosen
  cases e : v.mode <;> rw [e] at h <;> dsimp only [Branch.valid] at h ⊢
  · exact ⟨i.unit h.1,by rw [←i.add];exact i.unit h.2⟩
  · rw [h,i.zero]
  rw [←i.add,h,i.zero]

omit [Domain K] in
theorem extendOn (i : Hom K R) : On (i.f E.A) (i.f E.B) (i.f v.X) (i.f v.Y) := by
  have e := congrArg i.f v.onCurve
  simp only [i.add,i.mul] at e;exact e

theorem extendZero (i : Hom K R) : i.f v.X=0 ∨ i.f v.X+i.f E.A=0 → i.f v.Y=0 := by
  intro h
  by_cases w : v.X=0 ∨ v.X+E.A=0
  · have a := v.onCurve;unfold On at a
    have p : v.Y=0 := sqZero (by grind)
    rw [p,i.zero]
  have x := i.unit (x:=v.X) (solveK (by grind) 1)
  have y := i.unit (x:=v.X+E.A) (solveK (by grind) 1)
  rw [i.add] at y
  obtain ⟨m,a⟩ := x
  obtain ⟨n,b⟩ := y
  have z : (1:R)=0 := by grind
  have := congrArg (fun t => t*i.f v.Y) z;grind

theorem extendTags (i : Hom K R) :
    i.f v.tags.a=v.mode.a (i.f E.A) (i.f E.B) (i.f v.X) ∧
    i.f v.tags.b=v.mode.b (i.f E.A) (i.f E.B) (i.f v.X) := by
  dsimp only [tags];cases v.mode <;> simp only [Branch.a,Branch.b,i.add,i.mul,and_self]

end FinitePt
end Sel05
