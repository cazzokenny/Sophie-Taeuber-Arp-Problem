import Plus.SkewWall
open Std Lean.Grind Orientation.Four
namespace Frames39.Slice
set_option maxHeartbeats 1250000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {m : Slice I K} {x c : I → K} {e A : K}

def move (x v : I → K) (t : K) := fun i => x i+t*v i
structure Affine (m : Slice I K) : Prop where
  shifts : ∀ x v t,m.points x → m.dirs v → m.points (move x v t)
  first : ∀ x v t i,m.R (move x v t) i=m.R x i+t*m.R v i
  second : ∀ x v t i,m.S (move x v t) i=m.S x i+t*m.S v i
  alternating : ∀ x v t,m.omega (diff (move x v t) x) x=t*m.omega v x

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem homogeneity (f : Affine m) (x v : I → K) (t A : K) :
    m.flux A (diff (move x v t) x) x=t*m.flux A v x := by
  have r : m.form (diff (move x v t) x) x (m.B A x)=fun i => t*m.form v x (m.B A x) i := by
    funext i
    unfold form;rw [m.rowR,m.rowS,f.first,f.second];dsimp only [diff,move];grind
  unfold flux;rw [r,sumScale,f.alternating];grind

theorem stay (L : List I) (h : ∀ i,e*(c i)^2<c i*x i) (v : I → K) :
    around (fun t => ∀ i∈L,e*(c i)^2<c i*move x v t i) 0 := by
  induction L with
  | nil => exact ⟨-1,1,by grind,by grind,by simp⟩
  | cons i l ih =>
    have k := linearAround (m:=c i*v i) (k:=c i*x i-e*c i^2) (t:=0) (by have := h i;grind)
    obtain ⟨a,b,d,g,r⟩ := interAround k ih
    refine ⟨a,b,d,g,?_⟩
    intro y hy hz
    obtain ⟨u,w⟩ := r y hy hz
    exact List.forall_mem_cons.mpr ⟨by unfold move;grind,w⟩

def VI (m : Slice I K) (A : K) (c : I → K) (e : K) :=
  ∃ x,m.cut c e x ∧ ∀ y,m.cut c e y → m.flux A (diff y x) x≤0

theorem stationary (f : Affine m) (r : m.points x)
    (s : ∀ i,e*(c i)^2<c i*x i)
    (j : ∀ y,m.cut c e y → m.flux A (diff y x) x≤0) :
    m.tests x (m.B A x) := by
  intro v hv
  obtain ⟨a,b,l,h,k⟩ := stay m.faces s v
  obtain ⟨u,g,t⟩ := between l
  obtain ⟨w,z,q⟩ := between h
  have chk (t : K) (g : a<t) (d : t<b) : t*m.flux A v x≤0 := by
    rw [←homogeneity f]
    exact j _ ⟨f.shifts x v t r hv,fun i => by have := k t g d i (m.all i);grind⟩
  have a1 := chk u g (by grind);have a2 := chk w (by grind) q
  have zero : m.flux A v x=0 := by
    by_cases b : 0<m.flux A v x
    · have := OrderedRing.mul_lt_mul_of_pos_left b z;grind
    by_cases d : m.flux A v x<0
    · have := OrderedRing.mul_lt_mul_of_pos_right d (show 0< -u by grind);grind
    grind
  unfold flux at zero;grind

/-- The finite-dimensional comparison principle and a uniform bound on
the nonsingular part are explicit inputs of this result. -/
theorem existsOfVI (f : Affine m) (a : 0<A) (p : m.points c) (n : ∀ i,c i≠0)
    (bound : ∃ T,∀ x,m.points x → (∀ i,0<c i*x i) → m.boundTerm A c x≤T)
    (vi : ∀ e,0<e → e<1 → m.VI A c e) :
    ∃ x,m.reduced A x ∧ (∀ i,0<c i*x i) ∧
       ∀ y,m.reduced A y → (∀ i,0<c i*y i) → x=y := by
  classical
  obtain ⟨T,u⟩ := bound
  obtain ⟨l,r,g,h,z⟩ := linearAround (m:= -T) (k:=A) (t:=0) (by grind)
  obtain ⟨e,ep,sm⟩ := between (show (0:K)<(if r<1 then r else 1) by grind)
  have e1 : e<1 := by grind
  have q : e*T<A := by have := z e (by grind) (by grind);grind
  obtain ⟨x,k,j⟩ := vi e ep e1
  have c0 : m.cut c e c := ⟨p,fun i => by
    have := OrderedRing.mul_lt_mul_of_pos_right e1 (OrderedRing.sq_pos (n i));grind⟩
  have b := k.positive ep n
  have s := interior a ep n k q (u x k.1 b) (j _ c0)
  have root : m.reduced A x := ⟨k.1,k.nonzero ep n,stationary f k.1 s j⟩
  refine ⟨x,root,b,?_⟩
  intro y w hy
  have same : ∀ i,0<x i*y i := by
    intro i
    have o := OrderedRing.mul_lt_mul_of_pos_left (b i) (hy i)
    by_cases t : 0<x i*y i
    · exact t
    have := OrderedRing.mul_le_mul_of_nonneg_left (show x i*y i≤0 by grind)
      (OrderedRing.sq_nonneg (a:=c i))
    grind
  exact (unique a root.root w.root same).1
#print axioms existsOfVI
end Frames39.Slice
