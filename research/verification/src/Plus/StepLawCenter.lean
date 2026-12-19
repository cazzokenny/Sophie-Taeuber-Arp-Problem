import Plus.StepLawStrata
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1600000

def PairAt (q : Nat) (d e f i j X : Int) :=
  AllPowers q d X ∧ AllPowers q e (X+i) ∧ AllPowers q f (X+(i+j))

def Accept (g : Int → Int → Bool) (d e f i j X : Int) :=
  g d X=true ∧ g e (X+i)=true ∧ g f (X+(i+j))=true

variable {X Y a b c d e f i j : Int}

theorem neighbor2 (r : ¬4∣d) (h : at2 d X=true)
    (w : 32∣X-Y) (u : ¬8∣Y) : AllPowers 2 d Y := by
  apply good2 r _ (by omega)
  unfold at2 at *
  split at h
  next k =>
    simp only [k,↓reduceIte,Bool.or_eq_true,beq_iff_eq] at h ⊢
    rcases h with e|(e|e)|e
    · omega
    · exact .inr (.inl (.inl (by omega)))
    · exact .inr (.inl (.inr (by omega)))
    exfalso
    apply u
    have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e
    omega
  next k =>
    simp only [k,↓reduceIte,Bool.or_eq_true,beq_iff_eq] at h ⊢
    rcases h with e|e|e
    · omega
    · exact .inr (.inl (by omega))
    exfalso
    have r := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e
    obtain ⟨l,rfl⟩ := (show 2∣d by omega)
    omega

theorem neighbor3 (r : ¬9∣d) (h : at3 d X=true)
    (w : 9∣X-Y) (u : ¬9∣Y) : AllPowers 3 d Y := by
  apply good3 r _ u
  unfold at3 at *
  split at h <;> rename_i k <;> simp only [k,↓reduceIte,Bool.or_eq_true,beq_iff_eq] at * <;> omega

def Small (i j : Int) := 1≤i ∧ i≤2 ∧ 1≤j ∧ j≤2

theorem center2 (l : Small i j) (u : ¬4∣d) (v : ¬4∣e) (w : ¬4∣f)
    (h : Accept at2 d e f i j X) : ∃ Y, PairAt 2 d e f i j Y := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨_,_,_,_⟩ := l
  by_cases k : 32∣X
  · exact ⟨0,trivialRoot _ _,neighbor2 v b (by omega) (by omega),neighbor2 w c (by omega) (by omega)⟩
  by_cases m : 32∣X+i
  · exact ⟨-i,neighbor2 u a (by omega) (by omega),by rw [show ∀ x : Int, -x+x=0 by intro x;omega];exact trivialRoot _ _,
      neighbor2 w c (by omega) (by omega)⟩
  by_cases n : 32∣X+(i+j)
  · exact ⟨-(i+j),neighbor2 u a (by omega) (by omega),neighbor2 v b (by omega) (by omega),
      by rw [show ∀ x : Int, -x+x=0 by intro x;omega];exact trivialRoot _ _⟩
  exact ⟨X,good2 u a k,good2 v b m,good2 w c n⟩

theorem center3 (l : Small i j) (u : ¬9∣d) (v : ¬9∣e) (w : ¬9∣f)
    (h : Accept at3 d e f i j X) : ∃ Y, PairAt 3 d e f i j Y := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨_,_,_,_⟩ := l
  by_cases k : 9∣X
  · exact ⟨0,trivialRoot _ _,neighbor3 v b (by omega) (by omega),neighbor3 w c (by omega) (by omega)⟩
  by_cases m : 9∣X+i
  · exact ⟨-i,neighbor3 u a (by omega) (by omega),by rw [show ∀ x : Int, -x+x=0 by intro x;omega];exact trivialRoot _ _,
      neighbor3 w c (by omega) (by omega)⟩
  by_cases n : 9∣X+(i+j)
  · exact ⟨-(i+j),neighbor3 u a (by omega) (by omega),neighbor3 v b (by omega) (by omega),
      by rw [show ∀ x : Int, -x+x=0 by intro x;omega];exact trivialRoot _ _⟩
  exact ⟨X,good3 u a k,good3 v b m,good3 w c n⟩
end Local05
