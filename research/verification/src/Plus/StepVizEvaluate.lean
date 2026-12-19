import Plus.StepVizMatrix
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

variable {I K : Type} [Field K]

def dot (u : Face → Int) (v : Face → K) := total faces (fun i => (u i:K)*v i)
def leg (x : Board K) (b : Bool) := fun i : Face => x (i,b)
def D (K : Type) [Field K] : Hor ⊕ Vert → Form Slot K
  | .inl a => fun x => dot (Y a) (leg x false)
  | .inr a => fun x => dot (X a) (leg x true)

theorem dotLin (u : Face → Int) (b : Bool) :
    Linear (fun x : Board K => dot u (leg x b)) := by
  intro x y t;dsimp only [dot];rw [←mulSum,←addSum]
  apply sumEq;intro i _;unfold leg plus;grind

theorem Dlin (K : Type) [Field K] (j) : Linear (D K j) := by
  cases j <;> exact dotLin _ _

theorem killedIff (x : Board K) : Killed (D K) x ↔
    (∀ a,dot (Y a) (leg x false)=0) ∧ (∀ b,dot (X b) (leg x true)=0) := by
  constructor
  · exact fun h => ⟨fun a => h (.inl a),fun b => h (.inr b)⟩
  rintro ⟨h,k⟩ (a|b)
  · exact h _
  exact k _

theorem castZ (K : Type) [Field K] (L : List I) (u v : I → Int) :
    (timesZ L u v:K)=total L (fun a => (u a:K)*v a) := by
  induction L with
  | nil => simp [timesZ,total];grind
  | cons a L ih => simp only [timesZ,total,List.map_cons,List.sum_cons] at *;grind

theorem dotCast (K : Type) [Field K] (u v : Face → Int) :
    dot u (fun i => (v i:K))=(timesZ faces u v:K) := (castZ K faces u v).symm

theorem collapse (L : List I) (a : I → Int) (b : I → Face → Int) (v : Face → K) :
    total faces (fun j => (timesZ L a (fun u => b u j):K)*v j)=
    total L (fun u => (a u:K)*dot (b u) v) := by
  unfold dot
  simp only [castZ,←mulSum]
  rw [crossSum L faces (fun u j => (a u:K)*((b u j:K)*v j))]
  apply sumEq;intro i _
  rw [CommSemiring.mul_comm,←mulSum]
  apply sumEq;intro j _;grind

theorem delta (i : Face) (v : Face → K) :
    total faces (fun j => (Cert.twice i j:K)*v j)=v i := by
  refine Eq.trans ?_ (oneSum faceOnce (allFaces i) v)
  apply sumEq;intro j _;unfold Cert.twice
  by_cases e : j=i
  · simp [e];grind
  simp [e,Ne.symm e];grind

theorem fieldCancel {a b c : K} (w : a≠0) (t : a*b=a*c) : b=c := by
  have h := congrArg (fun v => a⁻¹*v) t
  dsimp only at h
  rw [←Semiring.mul_assoc,←Semiring.mul_assoc,Field.inv_mul_cancel w] at h;grind

theorem productNZ {a b : K} (x : a≠0) (y : b≠0) : a*b≠0 :=
  fun h => y (fieldCancel x (by grind))
end Frame09
