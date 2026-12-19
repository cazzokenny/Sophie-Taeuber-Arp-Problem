import Plus.StepVizOrthogonal
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

variable {K : Type} [Field K] {x y : Board K}

theorem killedPlus (u : Killed (D K) x) (v : Killed (D K) y) (t : K) :
    Killed (D K) (plus x t y) := by
  intro j;rw [Dlin K j _ _ _,u j,v j];grind

theorem rigid (w : Large K) (k : Killed (D K) x) (h : Killed (D K) (flip x))
    (t : ∀ b,x (0,b)=0) : x=(fun _ => 0) := by
  obtain ⟨a,b⟩ := (killedIff x).mp k
  obtain ⟨c,d⟩ := (killedIff _).mp h
  funext z;obtain ⟨i,j⟩ := z;cases j
  · exact commonZero w (leg x false) d a (t _) _
  exact commonZero w (leg x true) b c (t _) _

def primary (K : Type) [Field K] (i : Face) : Board K :=
  fun ⟨j,b⟩ => if b then 0 else (col i j:K)
def residual (K : Type) [Field K] (i : Face) : Board K :=
  fun ⟨j,b⟩ => if b then 0 else (oth i j:K)

theorem primaryKilled (K : Type) [Field K] (i : Face) : Killed (D K) (primary K i) := by
  apply (killedIff _).mpr
  constructor
  · intro a
    change dot (Y a) (fun j => (col i j:K))=0
    rw [dotCast,Cert.width];grind
  intro a;apply sumZero;intro j _;dsimp only [leg,primary,if_true];grind

theorem residualKilled (K : Type) [Field K] (i : Face) : Killed (D K) (flip (residual K i)) := by
  apply (killedIff _).mpr
  constructor
  · intro a;apply sumZero;intro j _;simp only [leg,flip,residual,Bool.not_false,if_true];grind
  intro a
  change dot (X a) (fun j => (oth i j:K))=0
  rw [dotCast,Cert.height];grind

namespace Grouping
variable (G : Grouping)
def Single (i : Face) := ∀ j,G.r j=G.r i → j=i

theorem singleOuter : G.Single 0 := by intro j;rw [G.oneOuter,G.outer];exact id

theorem stays (w : Large K) (i : Face) (s : G.Single i) (x : Board K) (b : Bool) :
    G.avg x (i,b)=x (i,b) := by
  have v := G.block _ (G.representative i)
  let c := b ^^ G.swap i
  have h : G.row (G.r i) c x=total (G.members (G.r i)) (fun _ => x (i,b)) := by
    apply sumEq;intro j e;rw [s j ((G.inMembers _ _).mp e)]
    simp [aligns,c]
  change ((G.members (G.r i)).length:K)⁻¹*G.row (G.r i) c x=_
  rw [h,totalConst,←Semiring.mul_assoc,Field.inv_mul_cancel (w _ v.1 v.2)];grind

theorem together (w : Large K) (i : Face) (s : G.Single i) :
    G.avg (plus (primary K i) 1 (residual K i))=plus (primary K i) 1 (residual K i) := by
  apply G.fixed w
  intro a b p c
  by_cases v : a=i
  · rw [v] at p;rw [s b p.symm,v]
  have t : b≠i := fun h => v (s _ (p.trans (congrArg G.r h)))
  dsimp only [aligns,plus,primary,residual,oth]
  simp only [v,t,if_false]
  cases (c ^^ G.swap a) <;> cases (c ^^ G.swap b) <;> simp <;> grind

theorem forced (w : Large K) (n : G.count<24) (t : ¬RankAtLeast (G.tests K) (D K) (25-G.count))
    (i : Face) (s : G.Single i) : G.avg (primary K i)=primary K i := by
  let x := primary K i
  let y := residual K i
  let z := plus (G.avg x) (-1) x
  have u : Killed (D K) x := primaryKilled _ _
  have v : Killed (D K) (flip y) := residualKilled _ _
  have l := G.invariant w n (D K) (Dlin K) isotropic t
  have q : Killed (D K) z := killedPlus (l _ u) u _
  have r : Killed (D K) (flip z) := by
    have g : G.avg (plus x 1 y)=plus x 1 y := G.together w i s
    rw [G.avgLin] at g
    have h : flip z=plus (flip y) (-1) (G.avg (flip y)) := by
      rw [G.avgFlip];funext a;obtain ⟨j,b⟩ := a
      have f := congrFun g (j,!b)
      dsimp only [z,flip,plus] at f ⊢;grind
    rw [h];exact killedPlus v (l _ v) _
  have e := rigid w q r (fun b => by
    change G.avg x (0,b)+(-1)*x (0,b)=0
    rw [G.stays w 0 G.singleOuter];grind)
  funext a
  have b := congrFun e a
  change G.avg x a+(-1)*x a=0 at b
  change G.avg x a=x a;grind
end Grouping
end Frame09
