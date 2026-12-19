import Plus.SkewReal
import Plus.Elimination
open Std Lean.Grind LinearProof
namespace Frames39
set_option maxHeartbeats 1500000
variable {K I : Type} [Field K]

theorem sumScale (L : List I) (a : K) (f : I → K) :
    total L (fun i => a*f i)=a*total L f := by
  induction L with
  | nil => simp [total];grind
  | cons i l ih => simp only [total,List.map_cons,List.sum_cons] at *;grind
theorem lin.sub (F : (I → K) → (I → K)) (l : LinearProof.lin F) (x y : I → K) (i : I) :
    F (diff x y) i=F x i-F y i := by
  rw [show diff x y=plus x (-1) y by funext j;dsimp only [diff,plus];grind,l];grind
def pairing (L : List I) (x y : I → K) := total L (fun i => x i*y i)
def paired (F G : (I → K) → (I → K)) := fun x i => F x i+G x i

/-- Input in a support basis indexed by the faces, after descent of the
residual rows. The pairing formula fixes the sign convention for omega. -/
structure Model (m : Slice I K) where
  W : (I → K) → (I → K)
  Z : (I → K) → (I → K)
  side : (I → K) → K
  lw : LinearProof.lin W
  lz : LinearProof.lin Z
  length : ∀ x c y, side (plus x c y)=side x+c*side y
  recover : ∀ x,(∀ i,W x i=0) → (∀ i,Z x i=0) → ∀ i,x i=0
  once : m.faces.Nodup
  frame : ∀ x,m.points x ↔ ∃ q,W q=x ∧ side q=1
  tangent : ∀ q,side q=0 → m.dirs (W q)
  area : ∀ q,total m.faces (fun i => diag (m.atRow (W q) (Z q) i))=3*(side q)^2
  descent : ∀ q v,m.dirs v →
    m.omega v (W q)=total m.faces (fun i => v i*Z q i-
        m.R v i*m.R (W q) i-m.S v i*m.S (W q) i)

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {m : Slice I K}
namespace Model
theorem nonnegative (M : Model m) (q : I → K) :
    0≤pairing m.faces (M.W q) (M.Z q) := by
  let g := fun i => -((m.R (M.W q) i)^2+(m.S (M.W q) i)^2)
  have v := (equality m.faces g (by
    intro i _
    have := OrderedRing.sq_nonneg (a:=m.R (M.W q) i)
    have := OrderedRing.sq_nonneg (a:=m.S (M.W q) i)
    unfold g;grind)).1
  have h : pairing m.faces (M.W q) (M.Z q)-total m.faces
      (fun i => diag (m.atRow (M.W q) (M.Z q) i))= -total m.faces g := by
    unfold pairing
    rw [←sumDiff,show -total m.faces g=(-1)*total m.faces g by grind,←sumScale]
    apply congrArg (total m.faces);funext i;dsimp only [diag,Slice.atRow,g];grind
  rw [M.area] at h
  have := OrderedRing.sq_nonneg (a:=M.side q)
  grind

theorem closed (M : Model m) (q : I → K)
    (o : pairing m.faces (M.W q) (paired M.W M.Z q)=0) : ∀ i,M.W q i=0 := by
  let f := fun i => -(M.W q i)^2
  have h := equality m.faces f (by
    intro i _;have := OrderedRing.sq_nonneg (a:=M.W q i);unfold f;grind)
  have e : total m.faces f=pairing m.faces (M.W q) (M.Z q)-
      pairing m.faces (M.W q) (paired M.W M.Z q) := by
    unfold pairing;rw [←sumDiff]
    apply congrArg (total m.faces);funext i;dsimp only [f,paired];grind
  have g := h.1
  have k := M.nonnegative q
  intro i
  have d := h.2 (by grind) i (m.all i)
  by_cases z : M.W q i=0
  · exact z
  have := OrderedRing.sq_pos z
  unfold f at d;grind

theorem trivialKer (M : Model m) (q : I → K) (z : ∀ i,paired M.W M.Z q i=0) :
    ∀ i,q i=0 := by
  have w := M.closed q (by
    unfold pairing
    have l : (fun i => M.W q i*paired M.W M.Z q i)=(fun _ : I => (0:K)) := by
      funext i;rw [z i];grind
    rw [l]
    have b := sumScale m.faces 0 (fun _ => (0:K))
    simp only [show (0:K)*0=0 by grind] at b;grind)
  apply M.recover q w;intro i;have g := z i;unfold paired at g;rw [w] at g;grind

theorem onto (M : Model m) (y : I → K) :
    ∃ q, paired M.W M.Z q=y := by
  have l : LinearProof.lin (paired M.W M.Z) := by
    intro x t c i;unfold paired;rw [M.lw,M.lz];grind
  have on (x : I → K) : onSet m.faces x := fun i a => False.elim (a (m.all i))
  obtain ⟨q,_,eq⟩ := eliminate _ _ M.once M.once rfl _ l (fun x _ => on _)
    (fun x _ z i => M.trivialKer _ z i) y (on y)
  exact ⟨q,eq⟩
#print axioms onto
end Model
end Frames39
