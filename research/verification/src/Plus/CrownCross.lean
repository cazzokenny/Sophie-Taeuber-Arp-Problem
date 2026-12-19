import Plus.CrownPairing
open Std Lean.Grind
namespace Exchange37
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {f g w : Vec}

theorem independent.nonzero (h : independent f g) : ¬null (f.cross g) := by
  intro m
  unfold null Vec.cross at m
  simp only at m
  have x := (h (-g.x) f.x (by grind) (by grind) (by grind)).2
  have y := (h (-g.y) f.y (by grind) (by grind) (by grind)).2
  have z := (h (-g.z) f.z (by grind) (by grind) (by grind)).2
  have := (h 1 0 (by grind) (by grind) (by grind)).1
  grind

theorem parallel (a : f.dot w=0) (b : g.dot w=0) : null (w.cross (f.cross g)) := by
  have eq : w.cross (f.cross g) =
      ⟨f.x*g.dot w-g.x*f.dot w,f.y*g.dot w-g.y*f.dot w,f.z*g.dot w-g.z*f.dot w⟩ := by
    simp only [Vec.cross,Vec.dot,Vec.mk.injEq];grind
  rw [eq,a,b];simp only [null];grind

theorem same_line (h : ¬null w) (k : null (w.cross f)) :
    ∃ t : Rat,w.scale t=f := by
  have divide (p q x y : Rat) (u : q≠0) (e : y*q=x*p) : p*q⁻¹*x=y := by
    have a := Field.inv_mul_cancel u
    calc
      _ = q⁻¹*(x*p) := by grind
      _ = q⁻¹*(y*q) := by rw [e]
      _ = y*(q⁻¹*q) := by grind
      _ = y := by rw [a];grind
  simp only [null,Vec.cross] at k h
  have ext (t : Rat) (hx : t*w.x=f.x) (hy : t*w.y=f.y) (hz : t*w.z=f.z) :
      w.scale t=f := by simp [Vec.scale,hx,hy,hz]
  by_cases a : w.x≠0
  · exact ⟨_,ext _ (divide f.x _ _ _ a (by grind))
      (divide _ _ _ _ a (by grind)) (divide _ _ _ _ a (by grind))⟩
  by_cases b : w.y≠0
  · exact ⟨_,ext _ (divide f.y _ _ _ b (by grind))
      (divide _ _ _ _ b (by grind)) (divide _ _ _ _ b (by grind))⟩
  have c : w.z≠0 := by grind
  exact ⟨_,ext _ (divide f.z _ _ _ c (by grind))
    (divide _ _ _ _ c (by grind)) (divide _ _ _ _ c (by grind))⟩

theorem scale_exists (h : independent f g) (u : ¬null w)
    (a : f.dot w=0) (b : g.dot w=0) : ∃ t : Rat,t≠0 ∧ w.scale t=f.cross g := by
  obtain ⟨t,e⟩ := same_line u (parallel a b)
  refine ⟨t,?_,e⟩
  intro z
  apply h.nonzero
  rw [←e,z];simp only [null,Vec.scale];grind
end Exchange37
