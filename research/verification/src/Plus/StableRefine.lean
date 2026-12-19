import Plus.StableMetric
open Std Lean.Grind LinearProof Frames39 Frames39.Grouping
open Poly.Spectrum (Triple tadd normD dotD MatrixData posD csD)
namespace Stable25
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

abbrev Rel (I : Type) := I → I → Prop
def flat (R : Rel I) (x : I → K) := ∀ i j, R i j → x i=x j
def agreesOn (M : MatrixData I K) (R : Rel I) (i j : I) (g : Turn K) :=
  ∀ x, flat R x → M.A x i = g (M.A x j)

def split (M : MatrixData I K) (G : Moves K) (R : Rel I) : Rel I :=
  fun i j => R i j ∧ ∃ g,G.ok g ∧ agreesOn M R i j g
def rounds (M : MatrixData I K) (G : Moves K) : Nat → Rel I
  | 0 => fun _ _ => True
  | n+1 => split M G (rounds M G n)
def final (M : MatrixData I K) (G : Moves K) := rounds M G (M.ids.length-1)

variable {M : MatrixData I K} {G : Moves K} {R S : Rel I}

theorem splitEquiv (h : Equivalence R) : Equivalence (split M G R) := by
  constructor
  · exact fun i => ⟨h.refl i,id,G.unit,fun _ _ => rfl⟩
  · rintro i j ⟨t,g,k,w⟩
    refine ⟨h.symm t,G.inv g,G.closed k,?_⟩
    intro x a;rw [w x a,G.left k]
  · rintro i j u ⟨t,g,k,w⟩ ⟨b,f,y,z⟩
    refine ⟨h.trans t b,g ∘ f,G.comp k y,?_⟩
    intro x a;rw [w x a,z x a];rfl

theorem equivalence (M : MatrixData I K) (G : Moves K) (n : Nat) : Equivalence (rounds M G n) := by
  induction n with
  | zero => exact ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩
  | succ _ ih => exact splitEquiv ih

/- Check one column per current class with the same symmetry on all columns. -/
open Classical in
noncomputable def column (R : Rel I) (i : I) : I → K :=
  fun j => if R j i then 1 else 0

theorem columns {i j : I} {g : Turn K} (h : Equivalence R) (k : G.ok g) :
    agreesOn M R i j g ↔ ∀ a,M.A (column R a) i=g (M.A (column R a) j) := by
  classical
  constructor
  · intro u a
    apply u
    intro b c s
    have e : R b a ↔ R c a := ⟨fun t => h.trans (h.symm s) t,fun t => h.trans s t⟩
    simp only [column];simp [e]
  intro u x t
  have step (L : List I) (y : I → K) (w : flat R y) (z : ∀ a,a∉L → y a=0) :
      M.A y i=g (M.A y j) := by
    induction L generalizing y with
    | nil =>
      rw [show y=fun _ => 0 by funext a;exact z a (by simp),M.zeroA,M.zeroA]
      have f := G.linear k (0,0,0) (0,0,0) 1
      rw [show tadd (0,0,0) 1 (0,0,0)=((0,0,0) : Triple K) by
        simp only [tadd,Prod.mk.injEq];grind] at f
      generalize g (0,0,0)=p at *
      rcases p with ⟨a,b,c⟩
      simp only [tadd,Prod.mk.injEq] at *;grind
    | cons a l ih =>
      by_cases m : y a=0
      · apply ih y w;intro b p
        by_cases q : b=a
        · rwa [q]
        exact z b (by simp [q,p])
      let f := fun b => if R b a then 0 else y b
      have v : flat R f := by
        intro b c s
        have e : R b a ↔ R c a := ⟨fun q => h.trans (h.symm s) q,fun q => h.trans s q⟩
        simp [f,e,w b c s]
      have o : ∀ b,b∉l → f b=0 := by
        intro b p
        by_cases q : b=a
        · simp [f,q,h.refl]
        simp [f,z b (by simp [q,p])]
      have a1 : y=plus f (y a) (column R a) := by
        funext b;dsimp only [plus,f,column];split
        · rename_i r;have := w b a r;grind
        grind
      have a2 := ih f v o
      have a3 := M.linear f (column R a) (y a) i
      have a4 := M.linear f (column R a) (y a) j
      rw [←a1,a2,u] at a3
      rw [←a1] at a4
      rw [a3,a4,G.linear k]
  exact step M.ids x t (fun a r => False.elim (r (M.full a)))

/-- A stable refinement survives every round, hence refines the final partition. -/
theorem coarsest (h : R=split M G R) (n : Nat) :
    ∀ i j,R i j → rounds M G n i j := by
  induction n with
  | zero => exact fun _ _ _ => trivial
  | succ n ih =>
    intro i j t
    have a : split M G R i j := by rwa [←h]
    obtain ⟨g,u,w⟩ := a.2
    exact ⟨ih i j t,g,u,fun x y => w x (fun r s f => y r s (ih r s f))⟩
end Stable25
