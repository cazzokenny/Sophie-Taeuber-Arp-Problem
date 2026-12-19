import Plus.SkewSystem
open Std Lean.Grind Orientation.Four
namespace Frames39
open Minty Slice
set_option maxHeartbeats 1500000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {D : Support I K} {A : K}

theorem Support.unique (a : 0<A) {q r : Vec I K} (p : D.equalAreas A q) (b : D.equalAreas A r)
    (s : ∀ i,0<D.W q i*D.W r i) : q=r := by
  obtain ⟨H⟩ := D.hasLift
  have eq (x : Vec I K) (h : D.equalAreas A x) :
      H.plane.RealRoot A (D.W x) (D.Z x) :=
    ⟨⟨x,rfl,h.1⟩,h.2.1,by rw [H.agree];exact h.2.2,fun v u => (H.model.descent x v u).symm⟩
  obtain ⟨w,z⟩ := Slice.unique a (eq q p) (eq r b) s
  exact H.model.liftUnique q r w z

/-- Boundedness is imposed on widths in the normalized width image.
The resulting solution and its uniqueness are in the original support basis. -/
theorem Support.boundedChamber (lub : completeOrder K) (a : 0<A)
    (norm : total D.L (fun _ => A)=3) (q : Vec I K) (one : D.side q=1)
    (nz : ∀ i,D.W q i≠0)
    (bounded : ∃ B,∀ r,D.side r=1 → (∀ i,0<D.W q i*D.W r i) → ∀ i,-B≤D.W r i ∧ D.W r i≤B) :
    ∃ r,D.equalAreas A r ∧ (∀ i,0<D.W q i*D.W r i) ∧
    ∀ s,D.equalAreas A s → (∀ i,0<D.W q i*D.W s i) → r=s := by
  obtain ⟨H⟩ := D.hasLift
  obtain ⟨B,lim⟩ := bounded
  have h : H.plane.bounded (D.W q) := by
    refine ⟨B,?_⟩
    rintro _ ⟨r,rfl,k⟩
    exact lim r k
  obtain ⟨r,g,j,u⟩ := H.model.oneSupport lub H.affinePlane H.pair H.firstLinear a norm
    ⟨q,rfl,one⟩ nz h
  exact ⟨r,(H.exact _ _).mp g,j,fun s e => u _ ((H.exact _ _).mpr e)⟩

/-- Reduced system with an arbitrary linear section of the width map.
All reduced conclusions also hold for any other such section. -/
theorem Lift.theoremOne (H : Lift D) (lub : completeOrder K) (a : 0<A)
    (norm : total D.L (fun _ => A)=3) :
    (∀ x,H.plane.reduced A x ↔ ∃ q,D.W q=x ∧ D.equalAreas A q) ∧
    (∀ x z h t,H.plane.ComplexRoot A x z h t →
        (∀ i,h i=0) ∧ (∀ i,t i=0) ∧ H.plane.RealRoot A x z) ∧
    (∀ x,H.plane.reduced A x → ∀ h,H.plane.dirs h →
      H.plane.tests h (H.plane.dB A x h) → ∀ i,h i=0) ∧
    (∀ x y,H.plane.reduced A x → H.plane.reduced A y → (∀ i,0<x i*y i) → x=y) ∧
    (∀ c,H.plane.points c → (∀ i,c i≠0) → H.plane.bounded c →
      ∃ x,H.plane.reduced A x ∧ (∀ i,0<c i*x i) ∧
      ∀ y,H.plane.reduced A y → (∀ i,0<c i*y i) → x=y) :=
  ⟨fun _ => H.eqns norm,fun _ _ _ _ => reality a,fun _ r _ => jacobian a r,
    fun _ _ u v p => (Slice.unique a u.root v.root p).1,
    fun _ => H.model.chamber lub H.affinePlane H.pair H.firstLinear a⟩
#print axioms Support.unique
#print axioms Support.boundedChamber
#print axioms Lift.theoremOne
end Frames39
