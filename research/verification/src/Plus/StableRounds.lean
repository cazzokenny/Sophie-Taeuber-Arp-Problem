import Plus.StableRefine
open Std Lean.Grind LinearProof Frames39 Frames39.Grouping
open Poly.Spectrum (Triple tadd normD dotD MatrixData posD csD)
namespace Stable25
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

open Classical
noncomputable def classes (R : Rel I) : List I → Nat
  | [] => 0
  | i::L => classes R L + if ∃ j∈L,R i j then 0 else 1

theorem limits (R : Rel I) (L : List I) :
    classes R L ≤ L.length ∧ (L≠[] → 1≤classes R L) := by
  induction L with
  | nil => simp [classes]
  | cons i L ih =>
    rw [classes,List.length_cons]
    by_cases n : L=[]
    · simp [n,classes]
    have := ih.2 n;split <;> omega

/-- A strict refinement adds a class, including when several original
classes split at the same time. -/
theorem increase {R S : Rel I} (r : Equivalence R) (s : Equivalence S)
    (le : ∀ i j,S i j → R i j) (L : List I) :
    classes R L ≤ classes S L ∧
    (classes R L=classes S L → ∀ i∈L,∀ j∈L,R i j → S i j) := by
  induction L with
  | nil => simp [classes]
  | cons a L ih =>
    have step (e : classes R (a::L)=classes S (a::L)) :
        classes R L=classes S L ∧ ((∃ j∈L,R a j) → (∃ j∈L,S a j)) := by
      have sub : (∃ j∈L,S a j) → (∃ j∈L,R a j) := by
        rintro ⟨j,m,x⟩;exact ⟨j,m,le a j x⟩
      rw [classes,classes] at e
      have := ih.1
      split at e <;> split at e <;> grind
    constructor
    · have := ih.1
      rw [classes,classes]
      split <;> split
      · omega
      · omega
      · rename_i n h
        obtain ⟨j,m,x⟩ := h
        exact False.elim (n ⟨j,m,le a j x⟩)
      omega
    intro e i m j n u
    have v := ih.2 (step e).1
    have row (x : I) (p : x∈L) (q : R a x) : S a x := by
      obtain ⟨y,b,c⟩ := (step e).2 ⟨x,p,q⟩
      exact s.trans c (v y b x p (r.trans (r.symm (le _ _ c)) q))
    rcases List.mem_cons.mp m with z|t <;> rcases List.mem_cons.mp n with w|g
    · rw [z,w];exact s.refl a
    · subst i;exact row _ g u
    · subst j;exact s.symm (row _ t (r.symm u))
    exact v _ t _ g u

variable (M : MatrixData I K) (G : Moves K)
theorem increments (n : Nat) (h : rounds M G n≠rounds M G (n+1)) :
    classes (rounds M G n) M.ids < classes (rounds M G (n+1)) M.ids := by
  obtain ⟨le,k⟩ := increase (equivalence M G n) (equivalence M G (n+1))
    (fun _ _ z => z.1) M.ids
  apply Nat.lt_of_le_of_ne le
  intro e;apply h;funext i j;apply propext
  exact ⟨k e i (M.full i) j (M.full j), fun z => z.1⟩

theorem stabilized (n : Nat) (m : M.ids≠[]) :
    rounds M G n=rounds M G (n+1) ∨ n+2 ≤ classes (rounds M G (n+1)) M.ids := by
  induction n with
  | zero =>
    by_cases e : rounds M G 0=rounds M G (0+1)
    · exact .inl e
    have := increments M G 0 e
    have := (limits (rounds M G 0) M.ids).2 m
    right;omega
  | succ n ih =>
    rcases ih with e|l
    · left;exact congrArg (split M G) e
    by_cases e : rounds M G (n+1)=rounds M G (n+1+1)
    · exact .inl e
    have := increments M G (n+1) e
    right;omega

theorem fixed : final M G=split M G (final M G) := by
  by_cases m : M.ids=[]
  · funext i
    have := M.full i;rw [m] at this;simp at this
  rcases stabilized M G (M.ids.length-1) m with e|f
  · exact e
  have := (limits (rounds M G (M.ids.length-1+1)) M.ids).1
  omega

theorem finalEquiv : Equivalence (final M G) := equivalence M G _
end Stable25
