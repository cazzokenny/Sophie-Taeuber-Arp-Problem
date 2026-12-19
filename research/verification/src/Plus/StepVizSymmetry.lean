import Plus.StepVizMean
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

variable {K : Type} [Field K]
theorem alignedB (u : Face → Bool) (x y : Board K) :
    metricB x y=total faces (fun i => aligns u x i false*aligns u y i true+
      aligns u x i true*aligns u y i false) := by
  apply sumEq;intro i _;unfold aligns;cases u i <;> simp <;> grind

namespace Grouping
variable (G : Grouping)

theorem perp (x y : Board K) (h : Null (G.tests K) y) : metricB (G.avg x) y=0 := by
  rw [alignedB G.swap,←G.regroup]
  apply sumZero;intro a u
  have t := G.testsIff.mp h a u
  calc
    _ = total (G.members a) (fun i => G.mean x a false*aligns G.swap y i true+
        G.mean x a true*aligns G.swap y i false) := by
      apply sumEq;intro i p;rw [G.reading,G.reading,(G.inMembers i a).mp p]
    _ = _ := by
      rw [addSum,mulSum,mulSum]
      unfold row at t;rw [t,t];grind

theorem avgLin (x y : Board K) (t : K) :
    G.avg (plus x t y)=plus (G.avg x) t (G.avg y) := by
  funext z;obtain ⟨i,b⟩ := z
  have v (a c) : G.row a c (plus x t y)=G.row a c x+t*G.row a c y := by
    unfold row;rw [←mulSum,←addSum];rfl
  dsimp only [avg,mean];rw [v]
  change _ = _ + t*_
  dsimp only [plus,avg,mean];grind

theorem avgFlip (x : Board K) : G.avg (flip x)=flip (G.avg x) := by
  funext z;obtain ⟨i,b⟩ := z
  dsimp only [avg,flip,mean,row]
  apply congrArg
  apply sumEq
  intro j _
  dsimp only [aligns,flip]
  cases b <;> cases G.swap i <;> cases G.swap j <;> rfl

theorem fixed (w : Large K) (x : Board K)
    (h : ∀ i j : Face,G.r i=G.r j → ∀ b,aligns G.swap x i b=aligns G.swap x j b) :
    G.avg x=x := by
  funext z;obtain ⟨i,b⟩ := z
  let c := b ^^ G.swap i
  have e : G.row (G.r i) c x=total (G.members (G.r i)) (fun _ => x (i,b)) := by
    apply sumEq;intro j l;rw [h j i ((G.inMembers _ _).mp l)]
    simp [aligns,c]
  have a := G.block _ (G.representative i)
  change ((G.members (G.r i)).length:K)⁻¹*G.row (G.r i) c x=x (i,b)
  rw [e,totalConst,←Semiring.mul_assoc,Field.inv_mul_cancel (w _ a.1 a.2)];grind

theorem agree {x : Board K} (h : G.avg x=x) (i j : Face) (t : G.r i=G.r j)
    (b : Bool) : aligns G.swap x i b=aligns G.swap x j b := by
  rw [←h,G.reading,G.reading,t]

theorem restricted (w : Large K) (x : Board K) (u : Null (G.tests K) x)
    (h : ∀ y,Null (G.tests K) y → metricB x y=0) : ∀ i,x i=0 := by
  apply (pairing K).sep x
  intro y
  have t := h _ (G.removes w y)
  have e : metricB x (G.avg y)=0 := (metricComm _ _).trans (G.perp y x u)
  rw [metricComm,metricLinear,metricComm (G.avg y),e,metricComm y] at t
  change metricB x y=0;grind

theorem invariant {J : Type} (w : Large K) (n : G.count<24) (D : J → Form Slot K)
    (l : ∀ j,Linear (D j)) (iso : ∀ x y,Killed D x → Killed D y → metricB x y=0)
    (t : ¬RankAtLeast (G.tests K) D (25-G.count)) (x : Board K) (h : Killed D x) :
    Killed D (G.avg x) := by
  have u : (G.tests K).length+2*(24-G.count)≤slots.length := by
    simp only [tests,slotCount,List.length_append,List.length_map,G.size];omega
  rw [show 25-G.count=24-G.count+1 by omega] at t
  exact preserve (pairing K) slots slotOnce allSlots (G.rows K) l u (G.restricted w) iso t h
    (G.removes w x) (G.perp x)
end Grouping
end Frame09
