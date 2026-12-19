import Plus.CrownImpulse
open Std Lean.Grind Perim08 Boundary36 Poly.Spectrum LinearProof
namespace Cut08
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J T R : Type} [DecidableEq I] [DecidableEq J]
variable {g : Plan I J T R} {a : Table (Load I J) R}

/-- A nontrivial transfer can be witnessed by an exchange against
    the reference tile in one of the two groups. -/
theorem Fits.witness (h : Fits g a) (xs : List I) (ys : List J)
    (full : ∀i,i∈xs) (all : ∀j,j∈ys) (b : ¬a.smallRank) :
    (∃i,¬g.cNull (impulse i)) ∨ (∃j,¬g.dNull (impulse j)) := by
  apply Classical.byContradiction;intro e
  have u (i) : g.cNull (impulse i) := Classical.byContradiction fun v => e (.inl ⟨i,v⟩)
  have v (j) : g.dNull (impulse j) := Classical.byContradiction fun w => e (.inr ⟨j,w⟩)
  let z : Load I J := fun _ => 0
  have q : ∀i,a.change z i=0 := by
    intro i
    have t := h.linear z z 1 i
    rw [show plus z 1 z=z by funext j;simp only [plus,z];grind] at t
    grind
  have g0 := (h.kernel z).mp q
  apply b
  apply one_column xs ys full all h.linear
  intro i hi
  apply (h.kernel _).mpr
  cases i with
  | none => exact False.elim (hi rfl)
  | some t =>
    cases t with
    | inl i =>
      have f : left (impulse (some (.inl i) : Coord I J))=impulse i := by
        funext j;simp [left,impulse]
      have k : right (impulse (some (.inl i) : Coord I J))=right z := by
        funext j;simp [right,impulse,z]
      rw [f,k];exact ⟨by simp [impulse],u i,g0.2.2⟩
    | inr j =>
      have f : left (impulse (some (.inr j) : Coord I J))=left z := by
        funext i;simp [left,impulse,z]
      have k : right (impulse (some (.inr j) : Coord I J))=impulse j := by
        funext i;simp [right,impulse]
      rw [f,k];exact ⟨by simp [impulse],g0.2.1,v j⟩

theorem Fits.cut {p m n : Nat} {S : Int} (h : Fits g a) (t : Resolved a 1)
    (hp : Poly.IsPrime p) (l : 11≤p) (law : a.totalLaw p S) (s : 0<S) (r : S<p)
    (xs : List I) (ys : List J) (full : ∀i,i∈xs) (all : ∀j,j∈ys)
    (c : Rank g.cNull m) (d : Rank g.dNull n) :
    Rank (fun x => ∀i,a.change x i=0) (m+n+1) ∧
    (∃x y i j,a.change x i*a.change y j≠a.change y i*a.change x j) ∧
    ((∃i,¬g.cNull (impulse i)) ∨ (∃j,¬g.dNull (impulse j))) := by
  have e := t.indicator hp l law s r
  refine ⟨h.rank c d,e,h.witness xs ys full all ?_⟩
  intro f
  obtain ⟨x,y,i,j,k⟩ := e
  exact k (f x y i j)
end Cut08
