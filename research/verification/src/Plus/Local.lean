import Plus.Four
namespace Poly
/-- The local arm statement at the exact unit scale 3/139.
    All support levels share a common denominator D. -/
def armStatement (k p : Nat) :=
  ∃ (D W : Int) (ps : List Box),
    0<D ∧ 0<W ∧ W*p=3*k*D ∧ ps.length=k ∧
    Covers ⟨0,W,0,D,0,W+D⟩ ps ∧
    (∀ q ∈ ps, q.ok ∧ cellsInColumns q (q.b-q.a).toNat*p = 6*D^2) ∧
    ps.Pairwise (fun a b => ¬Cong a b)
theorem arm139 : armStatement 18 139 := by
  let d : Int := 3808135643440380215066193368678400
  let w : Int := 1479419602487629723838665049702400
  obtain ⟨cnt,valid,distinct,balance⟩ := certGaparm
  have h : ∀ q ∈ tGaparm, q.ok ∧ q.area * (139:Nat) = 6*d*d := by
    simpa [rowOK, d] using List.all_eq_true.mp valid
  refine ⟨d,w,tGaparm,by decide,by decide,by decide,cnt,?_,?_,?_⟩
  · exact balanced_covers (by decide +kernel) (fun q hq => (h _ hq).1) balance
  · intro q hq
    obtain ⟨ok,area⟩ := h q hq
    refine ⟨ok,?_⟩
    rw [count_area _ ok,area];grind
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at distinct
    exact distinct.imp (fun e h => e h.eqKey)
#print axioms arm139
end Poly
