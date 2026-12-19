import Plus.StepVizEvaluate
import Plus.StepVizFactor
import Plus.StepVizFive
import Plus.StepVizOblique
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

open Cert
variable {K : Type} [Field K]

theorem span (x : Face → K) (h : ∀ b,dot (Y b) x=0) (i : Face) :
    x i=total vx (fun a => (X a i:K)*dot (path a) x) := by
  have t := collapse vy (back i) Y x
  have g := sumZero vy (v:=fun a => (back i a:K)*dot (Y a) x)
    (by intro a _;dsimp only;rw [h];grind)
  rw [←collapse vx (fun a => X a i) path x]
  calc
    _ = total faces (fun j => (cmp i j:K)*x j) := by simp only [complement];exact (delta i x).symm
    _ = _ := by
      rw [show total faces (fun j => (cmp i j:K)*x j)=
        total faces (fun j => (timesZ vx (fun a => X a i) (fun a => path a j):K)*x j) +
        total faces (fun j => (timesZ vy (back i) (fun a => Y a j):K)*x j) by
          rw [←addSum];apply sumEq;intro j _;unfold cmp;grind,t,g];grind

theorem orthogonal (x y : Face → K) (h : ∀ b,dot (Y b) x=0) (k : ∀ a,dot (X a) y=0) :
    total faces (fun i => x i*y i)=0 := by
  calc
    _ = total faces (fun i => total vx (fun a => dot (path a) x*((X a i:K)*y i))) := by
      apply sumEq;intro i _;rw [span x h i,CommSemiring.mul_comm,←mulSum]
      apply sumEq;intro a _;grind
    _ = _ := by
      rw [crossSum faces vx (fun i a => dot (path a) x*((X a i:K)*y i))]
      apply sumZero;intro a _;rw [mulSum];unfold dot at k;rw [k];grind

theorem isotropic (x y : Board K) (u : Killed (D K) x) (v : Killed (D K) y) :
    metricB x y=0 := by
  obtain ⟨a,b⟩ := (killedIff x).mp u
  obtain ⟨c,d⟩ := (killedIff y).mp v
  have e := orthogonal _ _ a d
  have g := orthogonal _ _ c b
  unfold metricB;rw [addSum]
  have r : total faces (fun i => x (i,true)*y (i,false))=0 := by
    refine Eq.trans ?_ g;apply sumEq;intro i _;unfold leg;grind
  unfold leg at e;rw [e,r];grind

theorem commonZero (w : Large K) (x : Face → K)
    (h : ∀ a,dot (X a) x=0) (k : ∀ b,dot (Y b) x=0) (z : x 0=0) (i : Face) : x i=0 := by
  have g (L : List Vert) := collapse L (dx i) X x
  have t := collapse vy (dy i) Y x
  have a := sumZero vx (v:=fun a => (dx i a:K)*dot (X a) x) (by intro j _;dsimp only;rw [h];grind)
  have b := sumZero vy (v:=fun a => (dy i a:K)*dot (Y a) x) (by intro j _;dsimp only;rw [k];grind)
  have n : (5:K)≠0 := by have := w 5 (by decide) (by decide);grind
  apply fieldCancel n
  calc
    _ = total faces (fun j => (combo i j:K)*x j) := by
      rw [←delta i x]
      rw [←mulSum]
      apply sumEq;intro j _;rw [joint];grind
    _ = total faces (fun j => (timesZ vx (dx i) (fun a => X a j):K)*x j) +
        total faces (fun j => (timesZ vy (dy i) (fun a => Y a j):K)*x j) := by
      rw [←addSum];apply sumEq;intro j _;unfold combo
      by_cases e : j=0
      · simp only [e,if_true,z];grind
      simp only [e,if_false];grind
    _ = _ := by rw [g,t,a,b];grind
end Frame09
