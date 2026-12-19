import Plus.MintyFamily
open Std Lean.Grind Orientation.Four
namespace Frames39.Minty
open Slice
set_option maxHeartbeats 1400000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {C : Vec I K → Prop} {F : Vec I K → Vec I K → K}
def decreasing (C : Vec I K → Prop) (F : Vec I K → Vec I K → K) :=
  ∀ x y,C x → C y → F y (diff y x)≤F x (diff y x)
def hemi (C : Vec I K → Prop) (F : Vec I K → Vec I K → K) :=
  ∀ x y,C x → C y → 0<F x (diff y x) →
    around (fun t => 0<F (segment x y t) (diff y x)) 0

theorem dual (lub : completeOrder K) (L : List I) (all : ∀ i,i∈L)
    (ne : ∃ x,C x) (d : determined C) (l : ∀ x,C x → linear (F x)) (v : convex C)
    {B : K} (bounds : ∀ x,C x → ∀ i,-B≤x i ∧ x i≤B) (h : decreasing C F) :
    ∃ x,C x ∧ ∀ y,C y → F y (diff y x)≤0 := by
  obtain ⟨x,g⟩ := feasible lub (makeCone ne l v bounds) L all L
  have u (f : Vec I K → K) (p : family C F f) : f x≤0 :=
    g f p (fun i b => False.elim (b (all i)))
  refine ⟨x,d x (fun f a r => u f (basic ne a r)),?_⟩
  intro y hy
  have e := l y hy
  apply u (fun z => F y (diff y z))
  refine ⟨?_,y,hy,1,by grind,?_⟩
  · intro a b t
    dsimp only
    simp only [e.subtract,e a b t,e.zero];grind
  · intro z hz;have := h z y hz hy;grind

/-- A finite-dimensional variational inequality on a bounded intersection
of closed affine halfspaces. No topological fixed point principle. -/
theorem solve (lub : completeOrder K) (L : List I) (all : ∀ i,i∈L)
    (ne : ∃ x,C x) (d : determined C) (l : ∀ x,C x → linear (F x)) (v : convex C)
    {B : K} (bounds : ∀ x,C x → ∀ i,-B≤x i ∧ x i≤B) (h : decreasing C F)
    (cont : hemi C F) : ∃ x,C x ∧ ∀ y,C y → F x (diff y x)≤0 := by
  obtain ⟨x,hx,g⟩ := dual lub L all ne d l v bounds h
  refine ⟨x,hx,?_⟩
  intro y hy
  by_cases k : F x (diff y x)≤0
  · exact k
  classical
  obtain ⟨a,b,r,s,u⟩ := cont x y hx hy (by grind)
  obtain ⟨t,p,q⟩ := between (show 0<(if b<1 then b else (1:K)) by grind)
  have m := v x y t hx hy (by grind) (by grind)
  have z := u t (by grind) (by grind)
  have e := l _ m
  have i := g _ m
  have w : diff (segment x y t) x=move (fun _ => 0) (diff y x) t := by
    funext j;unfold segment diff move;grind
  rw [w,e,e.zero] at i
  have := OrderedRing.mul_lt_mul_of_pos_left z p;grind
#print axioms solve
end Frames39.Minty
