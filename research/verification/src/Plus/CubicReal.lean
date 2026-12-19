import Plus.RootMap
open Std Lean.Grind Orientation.Four Frames39 Frames39.Minty Frames39.Slice
namespace Three.Real
set_option maxHeartbeats 3100000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {R x y : K}

def F (R x : K) := 3*R*x^2*(2-x)-16*(1-x)

theorem rise (p : 0<R) (l : 0≤x) (u : y≤1) (h : x<y) : F R x<F R y := by
  have a := OrderedRing.mul_lt_mul_of_pos_left (show 0<2-x-y by grind) (show 0<y-x by grind)
  have b := OrderedRing.mul_lt_mul_of_pos_left (show x*(2-x)<y*(2-y) by grind) (show 0<y by grind)
  have c := OrderedRing.mul_le_mul_of_nonneg_left (show 0≤2-x by grind) l
  have d := OrderedRing.mul_le_mul_of_nonneg_right (show x≤y by grind) (show 0≤x*(2-x) by grind)
  have e := OrderedRing.mul_lt_mul_of_pos_left (show x^2*(2-x)<y^2*(2-y) by grind) p
  unfold F;grind

theorem continuity (R x : K) : near (fun t => F R (x+t)) := by
  have a : near (fun t => x+t) := by
    rw [show (fun t => x+t)=(fun t => x+t*1) by funext;grind];exact affineNear _ _
  have g := (((constNear (3*R)).mul (a.mul a)).mul ((constNear 2).minus a)).minus
    ((constNear 16).mul ((constNear 1).minus a))
  simpa only [F,Semiring.pow_two] using g

theorem root (lub : completeOrder K) (p : 0<R) :
    ∃ x, 0<x ∧ x<1 ∧ F R x=0 ∧ ∀ y, 0≤y → y≤1 → F R y=0 → y=x := by
  classical
  have w : F R 0<0 := by unfold F;grind
  have d : 0<F R 1 := by unfold F;grind
  obtain ⟨x,h,k⟩ := lub (fun t => 0≤t ∧ t≤1 ∧ F R t≤0)
    ⟨0,by grind⟩ ⟨1,fun _ s => s.2.1⟩
  have z : 0≤x := h 0 (by grind)
  have a : x≤1 := k 1 (fun _ s => s.2.1)
  have l : 0≤F R x := by
    by_cases u : 0≤F R x
    · exact u
    have q : x<1 := by by_cases b : x=1 <;> grind
    obtain ⟨s,t,b,c,m⟩ := continuity R x (-1) 0 (by simp;grind)
    obtain ⟨y,r,g⟩ := between (show 0<(if t<1-x then t else 1-x) by grind)
    have := m y (by grind) (by grind)
    have := h (x+y) (by grind);grind
  have v : F R x≤0 := by
    by_cases u : F R x≤0
    · exact u
    have q : 0<x := by by_cases b : x=0 <;> grind
    obtain ⟨s,t,b,c,m⟩ := continuity R x 1 0 (by simp;grind)
    obtain ⟨y,r,g⟩ := between (show (if s< -x then -x else s)<0 by grind)
    have := m y (by grind) (by grind)
    have := k (x+y) (by
      intro f hf
      by_cases j : f≤x+y
      · exact j
      have := rise p (show 0≤x+y by grind) hf.2.1 (by grind)
      grind)
    grind
  refine ⟨x,by grind,by grind,by grind,?_⟩
  intro y g b m
  by_cases e : x<y
  · have := rise p z b e;grind
  by_cases f : y<x
  · have := rise p g a f;grind
  grind
#print axioms root
end Three.Real
