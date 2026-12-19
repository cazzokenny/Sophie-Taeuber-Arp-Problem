import Plus.StepVizWhole
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

open Cert

theorem spanY (x : Face → Rat) (h : ∀ a,dot (X a) x=0) (i : Face) :
    x i=total vy (fun b => (Y b i:Rat)*dot (fun j => back j b) x) := by
  calc
    _ = total faces (fun j => (cmp j i:Rat)*x j) := by
      have g (j : Face) : cmp j i=twice i j := by rw [complement];simp [twice,eq_comm]
      simp only [g];exact (delta i x).symm
    _ = total faces (fun j => (timesZ vx (fun a => path a i) (fun a => X a j):Rat)*x j) +
        total faces (fun j => (timesZ vy (fun b => Y b i) (fun b => back j b):Rat)*x j) := by
      rw [←addSum];apply sumEq;intro j _;unfold cmp
      rw [Rat.intCast_add,castZ,castZ,castZ,castZ]
      have t (L : List Vert) :
          total L (fun a => (X a j:Rat)*path a i)=total L (fun a => (path a i:Rat)*X a j) := by
        apply sumEq;intro a _;grind
      have s (L : List Hor) :
          total L (fun b => (back j b:Rat)*Y b i)=total L (fun b => (Y b i:Rat)*back j b) := by
        apply sumEq;intro a _;grind
      rw [t,s,Semiring.right_distrib]
    _ = _ := by
      rw [collapse vx _ X x,collapse vy _ (fun b j => back j b) x]
      have w := sumZero vx (v:=fun a => (path a i:Rat)*dot (X a) x)
        (by intro a _;dsimp only;rw [h];grind)
      rw [w];grind

theorem realize (v : Board Rat) (h : Killed (D Rat) v) : ∃ u,spans u=v := by
  obtain ⟨a,b⟩ := (killedIff v).mp h
  refine ⟨Sum.elim (fun i => dot (path i) (leg v false))
    (fun i => dot (fun j => back j i) (leg v true)),?_⟩
  funext z;obtain ⟨i,c⟩ := z
  cases c
  · exact (span _ a i).symm
  exact (spanY _ b i).symm

theorem evalSpan (u : Support → Rat) : Killed (D Rat) (spans u) := by
  apply (killedIff _).mpr
  constructor
  · intro b
    change total faces (fun i => (Y b i:Rat)*total vx (fun a => (X a i:Rat)*u (.inl a)))=0
    simp only [←mulSum]
    rw [crossSum faces vx (fun i a => (Y b i:Rat)*((X a i:Rat)*u (.inl a)))]
    apply sumZero;intro a _
    calc
      _ = u (.inl a)*total faces (fun i => (X a i:Rat)*Y b i) := by
        rw [←mulSum];apply sumEq;intro i _;grind
      _ = _ := by rw [crossZero];grind
  intro a
  change total faces (fun i => (X a i:Rat)*total vy (fun b => (Y b i:Rat)*u (.inr b)))=0
  simp only [←mulSum]
  rw [crossSum faces vy (fun i b => (X a i:Rat)*((Y b i:Rat)*u (.inr b)))]
  apply sumZero;intro b _
  calc
    _ = u (.inr b)*total faces (fun i => (X a i:Rat)*Y b i) := by
      rw [←mulSum];apply sumEq;intro i _;grind
    _ = _ := by rw [crossZero];grind
end Frame09
