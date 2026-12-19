import Plus.StablePacket
open Std Lean.Grind LinearProof Frames39 Frames39.Grouping
open Poly.Spectrum (Triple tadd normD dotD MatrixData posD csD)
namespace Stable25
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

variable {O : Rel I} {M : MatrixData I K} {G : Moves K} {r : I → I}
    {u : I → Turn K} {T : List I} {j k : I}

theorem tidyJoin {B C : List (Entry I K)} (b : tidy O G B) (c : tidy O G C) :
    tidy O G (B++C) := by
  intro e a;rcases List.mem_append.mp a with h|h
  · exact b _ h
  exact c _ h

theorem occursJoin {B C : List (Entry I K)} (l : occurs B j k ∨ occurs C j k) :
    occurs (B++C) j k := by
  rcases l with ⟨e,w,v⟩|⟨e,w,v⟩
  · exact ⟨e,List.mem_append.mpr (.inl w),v⟩
  exact ⟨e,List.mem_append.mpr (.inr w),v⟩

variable [DecidableEq I]
def centered (L : List I) (r : I → I) (x : I → K) :=
  ∀ i∈L, total (block L r i) x=0

theorem assemble (h : Gauge M G r u) (o : IndexOrder O) (L : List I) :
    ∃ E : List (Entry I K), tidy O G E ∧
      (∀ i∈L,∀ j∈L,O i j → r i=r j → occurs E i j) ∧
      ∀ x y, flat (final M G) y → centered L r (plus x (-1) y) →
        2*total L (M.area (plus x (-1) y)) ≤ edges M E x := by
  cases shape : L with
  | nil =>
    refine ⟨[],by simp [tidy],by simp,?_⟩
    intro x y _ _;simp [total,edges];grind
  | cons i T =>
    let S := i::T
    let B := block S r i
    let R := rest S r i
    have bi : i∈B := by simp [B,S,block]
    have mb (j : I) : j∈B ↔ j∈S ∧ r j=r i := by simp [B,block]
    have mr (j : I) : j∈R ↔ j∈S ∧ r j≠r i := by simp [R,rest]
    have l : R.length≤T.length := by simp [R,rest,S];exact List.length_filter_le _ _
    have eq (j : I) (z : j∈R) : block R r j=block S r j := by
      have n := ((mr j).mp z).2
      simp only [block,R,rest,List.filter_filter]
      apply List.filter_congr
      intro k _
      by_cases e : r k=r j <;> simp [e,n]
    obtain ⟨F,a,d,g⟩ := assemble h o R
    let A := terms O G u (size B)⁻¹ B
    have w := inverseSize (K:=K) bi
    refine ⟨A++F,tidyJoin (validTerms h o w _) a,?_,?_⟩
    · intro j m k n b v
      apply occursJoin
      by_cases t : r j=r i
      · exact .inl (hasTerms G u w ((mb j).mpr ⟨m,t⟩) ((mb k).mpr ⟨n,v.symm.trans t⟩) b)
      exact .inr (d _ ((mr j).mpr ⟨m,t⟩) _ ((mr k).mpr ⟨n,by grind⟩) b v)
    intro x y f z
    have q := g x y f (by
      intro j m;rw [eq j m];exact z j ((mr j).mp m).1)
    have b := blockBound h O bi (fun j m => ((mb j).mp m).2) x y f (z i (by simp))
    have e : total S (M.area (plus x (-1) y)) =
        total B (M.area (plus x (-1) y))+total R (M.area (plus x (-1) y)) := join S _ r i
    change 2*total S _ ≤ edges M (A++F) x
    have u1 : edges M (A++F) x=edges M A x+edges M F x := sumJoin _ _ _
    change 2*total B _ ≤ edges M A x at b
    rw [e,u1];grind
termination_by L.length
decreasing_by subst L;exact Nat.lt_succ_of_le l

def average (L : List I) (r : I → I) (x : I → K) (i : I) := mean (block L r i) x

theorem projection (h : Gauge M G r u) (x : I → K) :
    flat (final M G) (average M.ids r x) ∧
      centered M.ids r (plus x (-1) (average M.ids r x)) := by
  have eq (i j : I) (e : r i=r j) : average M.ids r x i=average M.ids r x j := by
    unfold average block;rw [e]
  refine ⟨fun i j e => eq _ _ ((h.equiv i j).mp e),?_⟩
  intro i m
  let B := block M.ids r i
  have bi : i∈B := by simp [B,block,m]
  have g : total B (plus x (-1) (average M.ids r x))=
      total B (fun j => x j-mean B x) := by
    apply sumEq;intro j w
    have b := eq j i (of_decide_eq_true (List.mem_filter.mp w).2)
    change average M.ids r x j=mean B x at b
    unfold plus;rw [b];grind
  rw [g,sumDiff,constSum,←meanIdentity bi];grind

omit [DecidableEq I] in
/-- Simultaneous certificate for all eligible pairs, built without
postulating a solution. Every listed weight is strictly positive. -/
theorem simultaneous (M : MatrixData I K) (G : Moves K) (o : IndexOrder O) :
    ∃ L : List (Entry I K), tidy O G L ∧
      (∀ i j,O i j → final M G i j → occurs L i j) ∧
      Form M G L (fun _ => 0) := by
  classical
  obtain ⟨r,u,h⟩ := gauge M G
  obtain ⟨L,a,w,k⟩ := assemble h o M.ids
  refine ⟨L,a,fun i j v e => w i (M.full i) j (M.full j) v ((h.equiv i j).mp e),
    fun e m => ⟨(a e m).2.1,by have := (a e m).2.2;grind⟩,zeroSum _ _ (by simp),?_⟩
  intro x
  obtain ⟨f,z⟩ := projection h x
  have b := k x _ f z
  have := totalArea M (plus x (-1) (average M.ids r x))
  have c : correction M (fun _ => 0) x=0 := zeroSum _ _ (fun _ _ => by grind)
  rw [c];grind
end Stable25
