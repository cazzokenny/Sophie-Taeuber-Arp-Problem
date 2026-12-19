import Plus.StableAssembly
open Std Lean.Grind LinearProof Frames39 Frames39.Grouping
open Poly.Spectrum (Triple tadd normD dotD MatrixData posD csD)
namespace Stable25
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

variable {M : MatrixData I K} {G : Moves K} {x : I → K} {O : Rel I} {i j : I}

/-- Entry lists encode finite nonnegative sums. Equal indices are
excluded by the chosen strict order. Repeated terms add their weights. -/
def possible (M : MatrixData I K) (G : Moves K) (O : Rel I) (i j : I) :=
  ∃ (L : List (Entry I K)) (c : I → K),
    (∀ e∈L,O e.i e.j) ∧ Form M G L c ∧ occurs L i j

/-- Study 25, first theorem. Existence for every final pair is
simultaneous, and zero multipliers are necessary in every form. -/
theorem criterion (p : positive M x) (G : Moves K) (o : IndexOrder O) :
    (∀ i j,O i j → (possible M G O i j ↔ final M G i j)) ∧
    (∀ L c,Form M G L c → ∀ i,c i=0) ∧
    ∃ L,tidy O G L ∧ Form M G L (fun _ => 0) ∧
      ∀ i j,O i j → (occurs L i j ↔ final M G i j) := by
  obtain ⟨L,t,h,f⟩ := simultaneous M G o
  refine ⟨?_,fun _ _ a => vanish p a,L,t,f,fun i j b => ⟨necessary p f,h i j b⟩⟩
  intro i j b
  constructor
  · rintro ⟨_,_,_,a,v⟩
    exact necessary p a v
  exact fun e => ⟨L,_,fun z m => (t z m).1,f,h i j b e⟩

/-- Read the conclusion on the equal-area solution itself. -/
theorem identical (p : positive M x) (o : IndexOrder O) (b : O i j)
    (m : final M G i j) : x i=x j ∧ ∃ g,G.ok g ∧ M.A x i=g (M.A x j) := by
  obtain ⟨L,t,f,v⟩ := (criterion p G o).2.2
  obtain ⟨e,y,q,rfl,rfl⟩ := (v i j b).mpr m
  obtain ⟨a,k⟩ := alignedRoot p f y q
  exact ⟨a,e.g,(t e y).2.1,k⟩

/-- The iteration below is given entirely by the signature columns
appearing in the manuscript. -/
def byColumns (M : MatrixData I K) (G : Moves K) : Nat → Rel I
  | 0 => fun _ _ => True
  | n+1 => fun i j => byColumns M G n i j ∧ ∃ g,G.ok g ∧
      ∀ b, M.A (column (byColumns M G n) b) i=g (M.A (column (byColumns M G n) b) j)

theorem signature (M : MatrixData I K) (G : Moves K) (n : Nat) :
    byColumns M G n=rounds M G n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i j
    rw [byColumns,rounds,ih]
    apply propext
    constructor
    · rintro ⟨w,g,h,b⟩
      exact ⟨w,g,h,(columns (equivalence M G n) h).mpr b⟩
    rintro ⟨w,g,h,b⟩
    exact ⟨w,g,h,(columns (equivalence M G n) h).mp b⟩

theorem orderedCriterion {n : Nat} {A : MatrixData (Fin n) K} {y : Fin n → K}
    (p : positive A y) (G : Moves K) {i j : Fin n} (b : i<j) :
    possible A G (fun i j => i<j) i j ↔ byColumns A G (A.ids.length-1) i j := by
  have o : IndexOrder (fun a b : Fin n => a<b) := by
    constructor <;> intro a b t <;> omega
  rw [signature];exact (criterion p G o).1 _ _ b
end Stable25
