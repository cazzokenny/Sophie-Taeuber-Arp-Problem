import Plus.Gate66Tables

/-! Direct statements for 04.02, 04.08 and 05.18.  Every input apart from
the size restriction is supplied by the perfect grid dissection. -/
open Poly HalfNet Net45 Ring65
namespace Gate66
variable {s : Int} {ps : List Box} {k : Nat}

theorem resolved (u : Narrow04.Index k) (g : Dissection s k ps) :
    NoSmall (hex s) ps ∧
      ∃n,Weave.Count s ps n ∧ 0<n ∧ 1+5*n≤k ∧
        (k=10 → n=1 ∧ ∀v w,active (hex s) (cuts (hex s) ps) v →
          active (hex s) (cuts (hex s) ps) w → Weave.Walk s ps v w) ∧
        (k=11 ∨ k=13 → n≤2) ∧ (k=17 → n≤3) :=
  proofOfTable u (clearTable u) g

theorem atLeastSix (u : Narrow04.Index k) (g : Dissection s k ps)
    {qs : List Box} (h : Division (hex s) qs) (j : Joins ps qs)
    (nontrivial : 2≤qs.length) : 6≤qs.length := by
  have b := (resolved u g).1 qs h j nontrivial
  exact Nat.lt_of_not_ge b

theorem study0402 (u : k=10 ∨ k=11 ∨ k=13) (g : Dissection s k ps) :
    NoSmall (hex s) ps :=
  (resolved (by unfold Narrow04.Index;omega) g).1

theorem study0408 (u : k=10 ∨ k=11 ∨ k=13) (g : Dissection s k ps) :
    ∃n,Weave.Count s ps n ∧ 0<n ∧ n≤2 ∧
      (k=10 → n=1 ∧ ∀v w,active (hex s) (cuts (hex s) ps) v →
        active (hex s) (cuts (hex s) ps) w → Weave.Walk s ps v w) := by
  obtain ⟨n,h,pos,_,a,b,_⟩ := (resolved (by unfold Narrow04.Index;omega) g).2
  refine ⟨n,h,pos,?_,a⟩
  rcases u with e|e
  · have one := (a e).1; omega
  exact b e

theorem tenConnected (g : Dissection s 10 ps) :
    Weave.Count s ps 1 ∧ ∀v w,active (hex s) (cuts (hex s) ps) v →
      active (hex s) (cuts (hex s) ps) w → Weave.Walk s ps v w := by
  obtain ⟨n,h,_,_,a⟩ := study0408 (.inl rfl) g
  obtain ⟨rfl,t⟩ := a rfl
  exact ⟨h,t⟩

theorem twoComponents (u : k=11 ∨ k=13) (g : Dissection s k ps) :
    ∃n,Weave.Count s ps n ∧ 0<n ∧ n≤2 := by
  obtain ⟨n,h,v,w,_⟩ := study0408 (.inr u) g
  exact ⟨n,h,v,w⟩

theorem study0518 (g : Dissection s 17 ps) :
    NoSmall (hex s) ps ∧ ∃n,Weave.Count s ps n ∧ 0<n ∧ n≤3 := by
  obtain ⟨d,n,h,v,_,_,_,w⟩ := resolved (.inr (.inr (.inr rfl))) g
  exact ⟨d,n,h,v,w rfl⟩

theorem componentBound (u : Narrow04.Index k) (g : Dissection s k ps) {n : Nat}
    (c : Weave.Count s ps n) : 0<n ∧ n≤(k-1)/5 ∧ (k=11 → n≤2) := by
  obtain ⟨m,h,v,w,_,_,_⟩ := (resolved u g).2
  have := c.unique h
  omega

#print axioms study0518
end Gate66
