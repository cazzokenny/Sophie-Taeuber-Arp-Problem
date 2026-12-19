import Plus.WidthCentre
open Std Lean.Grind Mixed
namespace Drift
open Dir
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {t : Six K} {N : Dir → Six K}

structure Complete (t : Six K) (N : Dir → Six K) : Prop extends Junctions t N where
  strict : ∀ i, 0 < get (C t) i
  positive : 0 < area t
  valid : ∀ i, sides (C (N i))
  equal : ∀ i, area (N i)=area t

theorem Complete.good (z : Complete t N) : sides (C t) := by
  have p := z.strict a; have q := z.strict b; have r := z.strict c
  have s := z.strict d; have u := z.strict e; have w := z.strict f
  unfold sides;simp only [get] at *;grind

theorem Complete.cost (z : Complete t N) (r : Dir) : 0 ≤ D t (N r) := by
  have p := z.positive
  have l := z.equal r
  have x : below (N r) (N r) := by unfold below;grind
  have g := mixed (R:=area t) z.good (z.valid r) (by grind) (by grind) x (by rw [l];grind)
  unfold D area form at *;grind

theorem Complete.rigid (z : Complete t N) (r : Dir) (h : D t (N r) ≤ 0) :
    related t (N r) 1 := by
  apply equalScale z.good (z.valid r) rfl (z.equal r) (b:=N r) _ z.positive
  · unfold D form at h;grind
  unfold below;grind

theorem weak (z : Complete t N) {g : Dir → K} (neg : ∀ i,g i≤0) : weighted t g ≤ 0 := by
  have h : below ⟨g a,g b,g c,g d,g e,g f⟩ ⟨0,0,0,0,0,0⟩ :=
    ⟨neg a,neg b,neg c,neg d,neg e,neg f⟩
  have l := monotone z.good h
  simp only [weighted,dot] at *;grind

theorem vanish (z : Complete t N) {g : Dir → K} (neg : ∀ i,g i≤0)
    (l : 0≤weighted t g) (i : Dir) : g i=0 := by
  have w (r : Dir) : get (C t) r*g r≤0 := by
    have h := OrderedRing.mul_le_mul_of_nonneg_left (neg r) (show 0≤get (C t) r from by
      have := z.strict r;grind)
    grind
  have h1 := w a;have h2 := w b;have h3 := w c
  have h4 := w d;have h5 := w e;have h6 := w f
  have q : 0≤get (C t) i*g i := by
    cases i <;> simp only [get,dot,weighted] at * <;> grind
  have := neg i
  by_cases k : g i<0
  · have := OrderedRing.mul_lt_mul_of_pos_left k (z.strict i);grind
  grind

theorem widthMaximum (z : Complete t N) (i : Dir) (le : ∀ r, width i (N r)≤width i t) :
    related t (N i) 1 ∧ related t (N (opp i)) 1 ∧ ∀ r, width i (N r)=width i t := by
  have q (r : Dir) : width i (N r)-width i t ≤ 0 := by have := le r;grind
  have w := weak z q
  have h := directional z.toJunctions i
  have u := z.cost i
  have v := z.cost (opp i)
  refine ⟨z.rigid i (by grind),z.rigid (opp i) (by grind),?_⟩
  intro r
  have := vanish z q (by grind) r;grind

theorem perimeterSum (h : Junctions t N) :
    D t (N a)+D t (N b)+D t (N c)+D t (N d)+D t (N e)+D t (N f) =
      weighted t (fun r => sum (N r)-sum t) := by
  have k : ∀ r, sum (N r)-sum t =
      (width a (N r)-width a t)+(width b (N r)-width b t)+(width c (N r)-width c t) := by
    intro r;simp only [sum,width,get,opp,nxt];grind
  have p := directional h a
  have q := directional h b
  have v := directional h c
  change D t (N a)+D t (N d) = _ at p
  change D t (N b)+D t (N e) = _ at q
  change D t (N c)+D t (N f) = _ at v
  simp only [weighted,dot,k] at p q v ⊢;grind

theorem perimeterMaximum (z : Complete t N) (le : ∀ r, sum (N r)≤sum t) :
    ∀ r, related t (N r) 1 := by
  have w := weak z (g:=fun r => sum (N r)-sum t) (by intro r;have := le r;grind)
  rw [←perimeterSum z.toJunctions] at w
  have p := z.cost a; have q := z.cost b; have r := z.cost c
  have s := z.cost d; have u := z.cost e; have v := z.cost f
  intro i;apply z.rigid i;cases i <;> grind
#print axioms widthMaximum
#print axioms perimeterMaximum
end Drift
