import Plus.CrownMesh
open Std Lean.Grind LinearProof
namespace Perim08
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]
open Poly.Spectrum
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem small_dev (x : Triple K) (h : normD x ≤ 0) :
    x.1=0 ∧ x.2.1=0 ∧ x.2.2=0 := by
  have a := OrderedRing.sq_nonneg (a:=x.1)
  have b := OrderedRing.sq_nonneg (a:=x.2.1)
  have c := OrderedRing.sq_nonneg (a:=x.2.2)
  unfold normD at h
  refine ⟨?_,?_,?_⟩ <;> apply Classical.byContradiction <;> intro e <;>
    have := OrderedRing.sq_pos e <;> grind

theorem Face.flat (s : Face K) (h : s.per=0) (m : normD s.dev≤0) :
    s.lens.a=0 ∧ s.lens.b=0 ∧ s.lens.c=0 ∧
    s.lens.d=0 ∧ s.lens.e=0 ∧ s.lens.f=0 := by
  obtain ⟨x,y,z⟩ := small_dev s.dev m
  simp only [per,dev,lens] at x y z h ⊢
  grind

theorem Face.collapse (s : Face K) (h : s.per=0) (m : normD s.dev≤0) :
    ∀t∈s.edges,t.p=t.r := by
  obtain ⟨a,b,c,d,e,f⟩ := s.flat h m
  simp only [lens] at a b c d e f
  simp [edges]
  grind

variable (a : Atlas)

theorem Atlas.injectiveZero (m : a.fits K) {q : Nat → K} (u : a.net.valid q)
    (h : ∀i∈a.net.tiles,a.per q i=0) : ∀i,q i=0 := by
  have t := a.energy m u
  have k : total (fun i => (a.per q i)^2) a.net.tiles=0 := by
    refine Eq.trans (sum_change (g:=fun _ => (0:K)) ?_) (sum_constant _)
    intro i b;rw [h i b];grind
  rw [k] at t
  have non := Poly.Spectrum.compare (fun _ => (0:K))
    (fun i => normD (a.dev q i)) a.net.tiles (fun _ _ => posD _)
  rw [sum_constant] at non
  have z : q 0=0 := by
    apply Classical.byContradiction
    intro e
    have := OrderedRing.sq_pos e
    grind
  have null := sharp (fun _ => (0:K)) (fun i => normD (a.dev q i))
    a.net.tiles (fun _ _ => posD _) (by rw [sum_constant];rw [z] at t;grind)
  apply a.anchor_zero m u z
  intro s w
  obtain ⟨i,b,e⟩ := List.mem_flatMap.mp w
  exact (a.atFace q i).collapse (h i b) (null i b) _ e
end Perim08
