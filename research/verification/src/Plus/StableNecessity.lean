import Plus.StableForm
open Std Lean.Grind LinearProof Frames39 Frames39.Grouping
open Poly.Spectrum (Triple tadd normD dotD MatrixData posD csD)
namespace Stable25
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

variable {M : MatrixData I K} {G : Moves K} {L : List (Entry I K)}
    {x y c : I → K} {R : Rel I} {i j : I}

theorem alignedOn (a : Form M G L c) (nonneg : 0≤edges M L y)
    (f : ∀ e∈L,0<e.w → y e.i=y e.j) {e : Entry I K} (m : e∈L) (b : 0<e.w) :
    M.A y e.i=e.g (M.A y e.j) := by
  have z (u : Entry I K) (k : u∈L) : value M y u≤0 := by
    have w := (a.legal u k).2
    unfold value delta
    by_cases v : u.w=0
    · rw [v];grind
    rw [f _ k (by grind)]
    have := OrderedRing.mul_le_mul_of_nonneg_left (posD (minus (M.A y u.i) (u.g (M.A y u.j)))) w
    grind
  obtain ⟨h,r⟩ := equality L (value M y) z
  unfold edges at nonneg
  have v := r (by grind) e m
  unfold value delta at v;rw [f _ m b] at v
  apply definite
  have n := posD (minus (M.A y e.i) (e.g (M.A y e.j)))
  by_cases k : 0<normD (minus (M.A y e.i) (e.g (M.A y e.j)))
  · have := OrderedRing.mul_pos b k;grind
  grind

/-- Direct induction on the splits replaces a positive-edge path argument.
On vectors constant on current blocks every active term is nonpositive. -/
theorem survives (p : positive M x) (a : Form M G L c) (n : Nat) :
    ∀ e∈L,0<e.w → rounds M G n e.i e.j := by
  induction n with
  | zero => exact fun _ _ _ => trivial
  | succ n ih =>
    intro e m b
    refine ⟨ih e m b,e.g,(a.legal e m).1,?_⟩
    intro y v
    exact alignedOn a (edgePositive p a y) (fun z k q => v _ _ (ih z k q)) m b

theorem necessary (p : positive M x) (a : Form M G L c) (w : occurs L i j) :
    final M G i j := by
  obtain ⟨e,m,b,rfl,rfl⟩ := w
  exact survives p a _ e m b

/-- The same fixed alignment works on every vector constant on the final
blocks. This is stronger than equality only at the equal-area solution. -/
theorem forcedAlignment (p : positive M x) (a : Form M G L c) {e : Entry I K}
    (m : e∈L) (b : 0<e.w) : agreesOn M (final M G) e.i e.j e.g := by
  intro y v
  exact alignedOn a (edgePositive p a y) (fun z k q => v _ _ (survives p a _ z k q)) m b

end Stable25
