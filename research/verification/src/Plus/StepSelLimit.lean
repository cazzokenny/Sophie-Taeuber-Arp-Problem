import Plus.StepSelCompact
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000

variable {q : Nat} [Place q] {f : Nat → Four Int}
structure Cell (q : Nat) (f : Nat → Four Int) (n : Nat) where
  pt : Four Int
  often : Often (fun i => Close q n pt (f i))

theorem initial (q : Nat) [Place q] (f : Nat → Four Int) :
    ∃ a, Often (fun i => Close q 0 a (f i)) := by
  obtain ⟨a,w⟩ := fourCells q 0 f (S:=fun _ => True) (fun i => ⟨i,Nat.le_refl _,trivial⟩)
  exact ⟨a,w.keep (fun _ e => e.2)⟩

theorem refineCell {n : Nat} (a : Cell q f n) :
    ∃ b : Cell q f (n+1), Close q n b.pt a.pt := by
  obtain ⟨b,w⟩ := fourCells q (n+1) f a.often
  obtain ⟨i,_,l,k⟩ := w 0
  exact ⟨⟨b,w.keep (fun _ e => e.2)⟩,k.combine (by omega) l.rev⟩

noncomputable def branch (q : Nat) [Place q] (f : Nat → Four Int) : (n : Nat) → Cell q f n
  | 0 => ⟨Classical.choose (initial q f),Classical.choose_spec (initial q f)⟩
  | n+1 => Classical.choose (refineCell (branch q f n))

theorem coherent (q : Nat) [Place q] (f : Nat → Four Int) (m n : Nat) (l : m≤n) :
    Close q m (branch q f n).pt (branch q f m).pt := by
  induction n with
  | zero =>
    have : m=0 := by omega
    subst m;exact ⟨.refl _ _ _,.refl _ _ _,.refl _ _ _,.refl _ _ _⟩
  | succ n ih =>
    by_cases g : m=n+1
    · subst m;exact ⟨.refl _ _ _,.refl _ _ _,.refl _ _ _,.refl _ _ _⟩
    have r := Classical.choose_spec (refineCell (branch q f n))
    rw [branch]
    exact r.combine (by omega) (ih (by omega))

def residues (w : Four (Z q)) (k : Nat) : Four Int :=
  ⟨w.t.res k,w.x.res k,w.y.res k,w.z.res k⟩

theorem compact (q : Nat) [Place q] (f : Nat → Four Int) :
    ∃ w : Four (Z q),∀ n,∃ i,n≤i ∧ Close q n (residues w n) (f i) := by
  have g := coherent q f
  let b (n : Nat) := (branch q f n).pt
  let x := Z.ofSeq (q:=q) (fun n => (b n).x) (fun _ _ r => (g _ _ r).2.1)
  let y := Z.ofSeq (q:=q) (fun n => (b n).y) (fun _ _ r => (g _ _ r).2.2.1)
  let z := Z.ofSeq (q:=q) (fun n => (b n).z) (fun _ _ r => (g _ _ r).2.2.2)
  let t := Z.ofSeq (q:=q) (fun n => (b n).t) (fun _ _ r => (g _ _ r).1)
  refine ⟨⟨t,x,y,z⟩,fun n => ?_⟩
  obtain ⟨i,l,r⟩ := (branch q f n).often n
  have c : Close q n (residues ⟨t,x,y,z⟩ n) (b n) :=
    ⟨wrap q n _,wrap q n _,wrap q n _,wrap q n _⟩
  exact ⟨i,l,c.combine (Nat.le_refl _) r⟩
end Sel05
