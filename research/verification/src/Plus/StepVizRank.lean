import Plus.StepVizRows
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

variable {I J K : Type} [Field K]

def Killed (D : J → Form I K) (x : Vec I K) := ∀ j,D j x=0
def Hits (F : List (Form I K)) (D : J → Form I K) {n : Nat} (r : Fin n → J) :=
  ∀ y : Fin n → K,∃ x,Null F x ∧ ∀ i,D (r i) x=y i

/-- Independent output coordinates on the domain cut out by F. -/
def RankAtLeast (F : List (Form I K)) (D : J → Form I K) (n : Nat) :=
  ∃ r : Fin n → J,Hits F D r

variable {F : List (Form I K)} {D : J → Form I K}

theorem hitMore (l : Rows F) (k : ∀ j,Linear (D j)) {n : Nat} {r : Fin n → J}
    (g : Hits F D r) {z : Vec I K} (v : Null F z) (u : ∀ i,D (r i) z=0)
    {j : J} (t : D j z≠0) : RankAtLeast F D (n+1) := by
  refine ⟨Fin.cases j r,fun y => ?_⟩
  obtain ⟨x,h,w⟩ := g (fun i => y i.succ)
  let a := (y 0-D j x)*(D j z)⁻¹
  refine ⟨plus x a z,l.close h v a,?_⟩
  intro i;cases i using Fin.cases with
  | zero =>
    simp only [Fin.cases_zero];rw [k j x z a]
    unfold a;rw [Semiring.mul_assoc,Field.inv_mul_cancel t];grind
  | succ b => simp only [Fin.cases_succ];rw [k (r b) x z a,w,u];grind

theorem constraints (l : Rows F) (k : ∀ j,Linear (D j)) {b : Nat}
    (g : ¬RankAtLeast F D (b+1)) :
    ∃ L : List (Form I K),Rows L ∧ L.length≤b ∧
      ∀ x,Null F x → (Null L x ↔ Killed D x) := by
  have grow (m : Nat) (r : RankAtLeast F D m) (u : m≤b) :
      (∃ L : List (Form I K),Rows L ∧ L.length≤b ∧
        ∀ x,Null F x → (Null L x ↔ Killed D x)) ∨ RankAtLeast F D (m+1) := by
    obtain ⟨f,h⟩ := r
    by_cases w : ∀ x,Null F x → (∀ i,D (f i) x=0) → Killed D x
    · left
      refine ⟨List.ofFn (fun i => D (f i)),?_,by simpa using u,?_⟩
      · intro a t
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp t;exact k _
      intro x v
      constructor
      · exact fun p => w _ v (fun i => p _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
      intro p a t;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp t;exact p _
    right
    apply Classical.byContradiction;intro m'
    exact w (fun x v t j => Classical.byContradiction fun p => m' (hitMore l k h v t p))
  have p (m : Nat) (a : m≤b+1) :
      (∃ L : List (Form I K),Rows L ∧ L.length≤b ∧
        ∀ x,Null F x → (Null L x ↔ Killed D x)) ∨ RankAtLeast F D m := by
    induction m with
    | zero => exact .inr ⟨Fin.elim0,fun _ => ⟨_,zeroRows l,fun i => Fin.elim0 i⟩⟩
    | succ m ih =>
      rcases ih (by omega) with e|e
      · exact .inl e
      exact grow _ e (by omega)
  exact (p _ (Nat.le_refl _)).resolve_right g
end Frame09
