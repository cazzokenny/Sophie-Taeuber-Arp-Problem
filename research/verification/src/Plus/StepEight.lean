import Plus.StepRank
import Plus.StepTable
import Plus.StepExamples
open Poly Peel Gaps05 Density05 Guill05 Curve05
namespace Entries05
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
variable {p : Nat}

/-- This is the whole additional implication needed. It includes the
passage from the counts to the arithmetic criterion. -/
def Eight (p : Nat) := ∀ i j, Parameters p i j →
    size (p%24) i j=8 → Ordinary p i j

theorem entry11 (a : p%24=5 ∨ p%24=13 ∨ p%24=17) : size (p%24) 1 1=8 := by
  rcases a with e|e|e <;> rw [e] <;> decide +kernel

theorem entry12 (a : p%24=7 ∨ p%24=11 ∨ p%24=19 ∨ p%24=23) : size (p%24) 1 2=8 := by
  rcases a with e|e|e|e <;> rw [e] <;> decide +kernel

theorem unresolved (a : p%24=1) :
    (casesIJ.all fun ij => decide (8<size (p%24) ij.1 ij.2))=true := by
  rw [a];decide +kernel

def Chart (p : Nat) (P : Nat → Prop) :=
  ((p%24=5 ∨ p%24=13 ∨ p%24=17) → Minimum P 3) ∧
  ((p%24=7 ∨ p%24=11 ∨ p%24=19) → Minimum P 4) ∧
  (p%24=23 → Minimum P 3 ∨ Minimum P 4)

theorem planeChart (hp : IsPrime p) (lp : 11≤p) (e : Eight p) : Chart p (Has p) := by
  have get (i j : Nat) (a : 1≤i) (b : i≤2) (c : 1≤j) (d : j≤2)
      (m : size (p%24) i j=8) : Has p (1+i+j) := by
    have h : Parameters p i j := ⟨hp,lp,by omega,by omega,by omega,by omega⟩
    exact plane h ((pointIff h).mp (e _ _ h m))
  have three (f : Has p 3) : Minimum (Has p) 3 := ⟨f,fun _ => lower hp lp⟩
  have four (r : p%24=7 ∨ p%24=11 ∨ p%24=19 ∨ p%24=23) : Has p 4 :=
    get 1 2 (by decide) (by decide) (by decide) (by decide) (entry12 r)
  refine ⟨fun r => three (get 1 1 (by decide) (by decide) (by decide) (by decide) (entry11 r)),?_,?_⟩
  · intro r;exact ⟨four (by omega),fun _ => residueFour hp lp r⟩
  intro r
  by_cases t : Has p 3
  · exact .inl (three t)
  refine .inr ⟨four (by omega),?_⟩
  intro m f
  have := lower hp lp f
  by_cases k : m=3
  · exact False.elim (t (k ▸ f))
  omega

theorem hexChart (hp : IsPrime p) (lp : 11≤p) (e : Eight p) :
    (p=11 ∧ ∀ n, ¬Fits p n) ∨ (11<p ∧ Chart p (Fits p)) := by
  by_cases a : p=11
  · subst p;exact .inl ⟨rfl,nowhere11⟩
  have transfer (r : 19≤p) : Chart p (Fits p) := by
    obtain ⟨x,y,z⟩ := planeChart hp lp e
    exact ⟨fun k => (sameMinimum hp r).mp (x k),fun k => (sameMinimum hp r).mp (y k),
      fun k => (z k).imp (sameMinimum hp r).mp (sameMinimum hp r).mp⟩
  refine .inr ⟨by omega,?_⟩
  by_cases k : 19≤p
  · exact transfer k
  have m := hp.2 2 (by decide) (by omega)
  have n := hp.2 3 (by decide) (by omega)
  rcases (show p=13 ∨ p=17 by omega) with rfl|rfl
  · exact ⟨fun _ => examples.2.1.2,by omega,by omega⟩
  exact ⟨fun _ => examples.2.2.2,by omega,by omega⟩
end Entries05
