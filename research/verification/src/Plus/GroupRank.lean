import Plus.GroupRows
open Std Lean.Grind
namespace Frames39.Grouping
open Minty Slice
set_option maxHeartbeats 1800000
variable {I K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def extra (L : List I) (i : I) (x y : I → K) : Fin (L.length+1) → K :=
  Fin.cases (x i) (sums L x y)

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem extraLinear (L : List I) (i : I) (x y u v : I → K) (t : K) :
    extra L i (move x y t) (move u v t)=move (extra L i x u) (extra L i y v) t := by
  funext j;cases j using Fin.cases <;>
    simp only [extra,move,sums,Fin.cases_zero,Fin.cases_succ] <;> grind

variable [DecidableEq I] {D : Support I K} {r : I → I}
theorem extraRank (h : ∀ i,r (r i)=r i) (q : I → K)
    (z : agrees r (factorSum D q)) (i : I) (ne : D.W q i≠D.W q (r i)) :
    rankAtLeast D r (D.L.length-(refs D.L r).length+1) := by
  rw [←lengthRef]
  let L := nonref D.L r
  refine ⟨extra L i,extraLinear _ _,?_⟩
  intro a
  obtain ⟨p,t⟩ := independent D r h (fun j => a j.succ)
  let u := delta r (D.W q) i
  let c := (a 0-delta r (D.W p) i)*u⁻¹
  have one := Field.inv_mul_cancel (show u≠0 by unfold u delta;grind)
  have scale : c*u=a 0-delta r (D.W p) i := by unfold c;rw [Semiring.mul_assoc,one];grind
  refine ⟨move p q c,?_⟩
  rw [D.lw,D.lz]
  funext j;cases j using Fin.cases with
  | zero =>
    simp only [extra,Fin.cases_zero,delta,move]
    unfold u delta at scale;grind
  | succ j =>
    have g := z (L.get j) (r (L.get j)) (h _).symm
    have w := congrFun t j
    simp only [extra,Fin.cases_succ,delta,move,sums,factorSum,L] at g w ⊢
    grind

theorem rankKernel (h : ∀ i,r (r i)=r i)
    (b : ¬rankAtLeast D r (D.L.length-(refs D.L r).length+1)) : fixedKernel D r := by
  intro q s
  have w (i : I) : D.W q i=D.W q (r i) := by
    by_cases a : D.W q i=D.W q (r i)
    · exact a
    exact False.elim (b (extraRank h q s i a))
  have g : agrees r (D.W q) := by intro i j e;rw [w i,w j,e]
  refine ⟨g,?_⟩
  intro i j e
  have := s i j e;have := g i j e;unfold factorSum at *;grind

/-- Study 39. The k-c independent combinations are onto. Any unequal
    pair in a class supplies a further independent functional.
    Ungrouped tiles count as singleton classes, leaving k-c unchanged. -/
theorem rankCriterion (h : ∀ i,r (r i)=r i) (q : I → K)
    (a : products r (D.W q) (D.Z q)) :
    rankAtLeast D r (D.L.length-(refs D.L r).length) ∧
    (¬rankAtLeast D r (D.L.length-(refs D.L r).length+1) →
      agrees r (D.W q) ∧ agrees r (D.Z q)) :=
  ⟨rankLower D r h, fun e => rigidity a (rankKernel h e)⟩
#print axioms rankCriterion
end Frames39.Grouping
