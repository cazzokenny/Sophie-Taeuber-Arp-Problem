import Plus.MintyOpen
open Std Lean.Grind Orientation.Four
namespace Frames39.Slice
open Minty
set_option maxHeartbeats 1250000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {m : Slice I K} {A e : K} {x c : I → K}

def fieldAt (m : Slice I K) (A : K) := fun x v => m.flux A v x
theorem sumNear (L : List I) (f : K → I → K) (g : ∀ i, near (fun t => f t i)) :
    near (fun t => total L (f t)) := by
  induction L with
  | nil => simpa [total] using constNear (0:K)
  | cons i l ih =>
    rw [show (fun t => total (i::l) (f t))=(fun t => f t i+total l (f t)) by funext;simp [total]]
    exact (g i).plus ih
theorem aroundFlux (p : Affine m) (b : Bilinear m) (A : K) (n : ∀ i,x i≠0) (u v : I → K) :
    near (fun t => m.flux A v (move x u t)) := by
  have r (i : I) : near (fun t => m.R (move x u t) i) := by
    simp only [p.first];exact affineNear _ _
  have s (i : I) : near (fun t => m.S (move x u t) i) := by
    simp only [p.second];exact affineNear _ _
  have g (i : I) : near (fun t => m.B A (move x u t) i) := by
    have a : near (fun t => move x u t i) := affineNear _ _
    have j := a.inv (by unfold move;have := n i;grind)
    have y := (((constNear A).plus ((r i).mul (r i))).plus ((s i).mul (s i))).mul j
    simpa only [B,Semiring.pow_two] using y
  unfold flux
  apply near.minus
  · apply sumNear
    intro i
    exact (((constNear (v i)).mul (g i)).minus ((constNear (m.R v i)).mul (r i))).minus
      ((constNear (m.S v i)).mul (s i))
  simp only [b.rhs];exact affineNear _ _

theorem continuousOnCut (p : Affine m) (b : Bilinear m) (a : 0<e)
    (n : ∀ i,c i≠0) (A : K) : hemi (m.cut c e) (m.fieldAt A) := by
  intro x y hx _ f
  have r := aroundFlux p b A (hx.nonzero a n) (diff y x) (diff y x)
  have z : move x (diff y x) 0=x := by funext i;dsimp only [move];grind
  unfold fieldAt at f
  obtain ⟨l,w,g,h,k⟩ := r 1 0 (by dsimp only;rw [z];grind)
  exact ⟨l,w,g,h,by intro t t1 t2;have := k t t1 t2;unfold fieldAt segment;grind⟩

theorem linearFlux (p : Affine m) (o : ∀ x, Minty.linear (fun v => m.omega v x))
    (x : I → K) (A : K) : Minty.linear (m.fieldAt A x) := by
  intro v w t
  have z : m.form (move v w t) x (m.B A x)=fun i =>
      m.form v x (m.B A x) i+t*m.form w x (m.B A x) i := by
    funext i;unfold form;rw [p.first,p.second];unfold move;grind
  have j : m.omega (move v w t) x=m.omega v x+t*m.omega w x := o x v w t
  unfold fieldAt flux;rw [z,totalPlus,sumScale,j];grind
#print axioms continuousOnCut
end Frames39.Slice
