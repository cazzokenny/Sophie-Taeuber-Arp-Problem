import Plus.RectPublish
open Contact Poly Peel
namespace Rect.Slope
set_option maxHeartbeats 1000000
variable {k n : Nat} {X Y δ : Rat} {t : Tile} {xs ys : List Box} {e d : Box}

def exhibit (n : Nat) (δ : Rat) (X Y : Rat) (start : Bool) :=
  ∃ xs w h, Sector (n+1) δ (cap n δ) xs [] ∧ LastPair w h xs ∧
    (if start=(decide ((n-1)%2=0)) then w=terminal (n-1) else h=n*terminal (n-1)) ∧
    ∃ e∈xs, occurs X Y n e ∧ twice xs e

theorem showPair (s : Sector (n+1) δ (cap n δ) xs []) {w h : Rat}
    (p : LastPair w h xs) (b : Bool)
    (l : if b=decide ((n-1)%2=0) then w=terminal (n-1) else h=n*terminal (n-1)) :
    exhibit n δ X Y b := by
  obtain ⟨e,he,g,r⟩ := p.seen
  simp only [shape,Prod.mk.injEq] at g
  refine ⟨_,_,_,s,p,l,e,he,?_,r⟩
  unfold occurs
  rw [g.1,g.2]
  split at l
  · exact .inl (.inl (by rw [l]))
  exact .inr (.inl (by rw [l];grind))

theorem examples (n : Nat) (p : 0<δ) (u : δ<1) (hn : 3≤n) (X Y : Rat) (b : Bool) :
    exhibit n δ X Y b := by
  have h : 0<(n:Rat) := Rat.natCast_pos.mpr (by omega)
  have eq : n-1+1=n := by omega
  cases b with
  | true =>
    obtain ⟨xs,z⟩ := alternating (n-1) (by omega) (x:=1) (by decide) h (by rw [eq];grind)
    have a : proper xs := by
      intro e he
      obtain ⟨l,r,x,_,y,_,k⟩ := z.good _ he
      exact ⟨l,r,x,y,k⟩
    obtain ⟨w,h,r,j,k⟩ := z.pair
    apply showPair (capped p u a (rowsFrom a z.fill)) r
    by_cases t : (n-1)%2=0
    · simp only [t,decide_true,if_true];rw [j t];grind
    · have f : decide ((n-1)%2=0)=false := by simp [t]
      rw [f,if_neg (by decide)]
      exact k (by omega)
  | false =>
    obtain ⟨xs,z⟩ := alternating (n-1) (by omega) (y:=1) h (by decide) (by rw [eq];grind)
    have a : proper (xs.map Box.flip) := by
      intro e he
      obtain ⟨r,m,rfl⟩ := List.mem_map.mp he
      have hb := z.good _ m
      simp only [Box.w,Box.h,Box.flip] at hb ⊢;grind
    obtain ⟨w,h,r,j,k⟩ := z.pair
    apply showPair (capped p u a (rowsFrom a (swapped z))) r.flip
    split
    · rename_i g
      have l : (n-1)%2≠0 := by intro e;rw [e] at g;contradiction
      rw [k (by omega)];grind
    · rename_i g
      have l : (n-1)%2=0 := by
        by_cases x : (n-1)%2=0
        · exact x
        have : decide ((n-1)%2=0)=false := by simp [x]
        exact False.elim (g this.symm)
      exact j l

/-- Theorem E in normalized coordinates. The conclusion records a
second occurrence in the same frame, which suffices for congruence. -/
theorem theoremE (m : k∈Thin.eight) :
    (∀ b, exhibit (k-1) (slope k) (width k) (height k) b) ∧
    ∀ (t : Tile) (xs ys : List Box) (e : Box), Sector k (slope k) t xs ys →
      occurs (width k) (height k) (k-1) e →
      (e∈xs → twice xs e) ∧ (e∈ys → twice ys e) := by
  obtain ⟨a,_,c,d,_⟩ := facts m
  exact ⟨examples _ c d (by omega) _ _,fun _ _ _ _ s r => eightForced m s r⟩
#print axioms theoremE
end Rect.Slope
