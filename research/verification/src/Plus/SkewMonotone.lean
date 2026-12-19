import Plus.SkewContinuity
open Std Lean.Grind Orientation.Four
namespace Frames39.Slice
open Minty
set_option maxHeartbeats 1450000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {m : Slice I K} {x y c : I → K} {A e : K}

theorem concaveStep (u : m.points x) (w : m.points y)
    (a : 0<A) (h : ∀ i,0<y i*x i) :
    m.flux A (diff y x) y≤m.flux A (diff y x) x := by
  let f := fun i => diag (m.atRow (diff y x) (diff (m.B A y) (m.B A x)) i)
  have b : ∀ i∈m.faces,f i≤0 := by
    intro i _
    have p := m.evalB A (x:=y) (by intro j;have k := h j;intro g;rw [g] at k;grind) i
    have q := m.evalB A (x:=x) (by intro j;have k := h j;intro g;rw [g] at k;grind) i
    unfold f;rw [atDiff]
    let v := m.atRow y (m.B A y) i
    let z := m.atRow x (m.B A x) i
    change diag v=A at p;change diag z=A at q
    have s : 0<diag (add v z)-(-1)*diag (sub v z) := by
      dsimp only [diag,add,sub] at p q ⊢;grind
    have t : polar (add v z) (sub v z)=0 := by
      dsimp only [diag,polar,add,sub] at p q ⊢;grind
    exact (control s t (by dsimp only [v,z,atRow,add,sub];have := h i;grind)).1
  have d := (equality _ _ b).1
  have s : m.omega (diff y x) y-m.omega (diff y x) x=0 := by
    rw [←m.linear,m.skew _ (m.parallel _ _ w u)]
  have r : f=fun i => m.form (diff y x) y (m.B A y) i-m.form (diff y x) x (m.B A x) i := by
    funext i;unfold f
    dsimp only [form,diag,atRow];rw [m.rowR,m.rowS];unfold diff;grind
  rw [r,sumDiff] at d;unfold flux;grind

theorem sameSign (k : m.cut c e x) (q : m.cut c e y) (p : 0<e) (n : ∀ i,c i≠0)
    (i : I) : 0<y i*x i := by
  have o := OrderedRing.mul_lt_mul_of_pos_left (k.positive p n i) (q.positive p n i)
  by_cases t : 0<y i*x i
  · exact t
  have := OrderedRing.mul_le_mul_of_nonneg_left (show y i*x i≤0 by grind)
    (OrderedRing.sq_nonneg (a:=c i))
  grind

theorem cutConvex (f : Affine m) (c : I → K) (e : K) : convex (m.cut c e) := by
  intro x y t hx hy p q
  refine ⟨f.shifts _ _ _ hx.1 (m.parallel _ _ hy.1 hx.1),?_⟩
  intro i
  have a := OrderedRing.mul_le_mul_of_nonneg_left (hx.2 i) (show 0≤1-t by grind)
  have b := OrderedRing.mul_le_mul_of_nonneg_left (hy.2 i) p
  unfold segment move diff;grind

theorem cutDefined (d : determined m.points) (c : I → K) (e : K) :
    determined (m.cut c e) := by
  intro x h
  refine ⟨d x (fun g z p => h g z (fun y hy => p y hy.1)),?_⟩
  intro i
  have z := h (fun y => e*(c i)^2-c i*y i) (by intro u v t;dsimp only [move];grind)
    (by intro y hy;have := hy.2 i;grind)
  grind
#print axioms concaveStep
end Frames39.Slice
