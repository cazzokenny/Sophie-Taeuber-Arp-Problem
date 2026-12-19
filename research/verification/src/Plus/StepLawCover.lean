import Plus.StepLawOrigin
open Gaps05
namespace Curve05
set_option maxHeartbeats 1300000
variable {A B : Rat} {p : Nat} {i j : Int}

theorem cover (h : Parameters p i j) (P : Point (left p i) (right p i j)) :
    ∃ k ∈ row (p%24) i j, ∃ T ∈ torsionList _ _, ∃ Q, Marked Q k ∧ Related P (plus Q T) := by
  have finite (t : (group (smooth h)).FiniteOrder P) :
      ∃ k ∈ row (p%24) i j, ∃ T ∈ torsionList _ _, ∃ Q, Marked Q k ∧ Related P (plus Q T) :=
    ⟨_,origin h,P,(torsionIff h _).mp t,_,.zero,by rw [leftId];exact Related.refl _⟩
  cases P with
  | infinity => exact finite ((fourPoints h _ _).mpr (.inl rfl))
  | affine X Y f =>
    by_cases e : Y=0
    · subst Y;exact finite ((group (smooth h)).two _ _)
    obtain ⟨x,y,z,r,w⟩ := fromOrdinary h f e
    obtain ⟨Q,t,k,l,u⟩ := image h r
    have a : xread (dbl (.affine X Y f))=xread (dbl Q) := by
      rw [dblX (smooth h),t,w];rfl
    have b : xread (dbl Q)≠0 := by
      rw [t];have := Rat.mul_pos r.x0 r.x0;grind
    obtain ⟨T,m,g⟩ := fibre h a b
    exact ⟨k,l,T,m,Q,u,g⟩

noncomputable def representative (A B : Rat) (k : Code) : Point A B := by
  classical
  exact if h : ∃ Q : Point A B, Marked Q k then Classical.choose h else .infinity

theorem selected {k : Code} {P : Point A B} (e : Marked P k) :
    Marked (representative A B k) k := by
  have h : ∃ Q : Point A B, Marked Q k := ⟨P,e⟩
  unfold representative
  rw [dif_pos h]
  exact Classical.choose_spec h

noncomputable def block (s : Smooth A B) (k : Code) : List (ModTwo s) :=
  (torsionList A B).map (fun T => proj s (plus (representative A B k) T))

theorem blockLength (s : Smooth A B) (L : List Code) :
    (L.flatMap (block s)).length=4*L.length := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    have a : (block s k).length=4 := by unfold block;rw [List.length_map];rfl
    rw [List.flatMap_cons,List.length_append,ih,a,List.length_cons]
    omega

theorem listed (h : Parameters p i j) (q : ModTwo (smooth h)) :
    q∈(row (p%24) i j).flatMap (block (smooth h)) := by
  obtain ⟨P,rfl⟩ := projOnto _ q
  obtain ⟨k,d,T,l,Q,t,u⟩ := cover h P
  have s := smooth h
  apply List.mem_flatMap.mpr
  exact ⟨k,d,List.mem_map.mpr ⟨T,l,((projEq s).mpr
    (Related.trans s u (Related.offset s (t.unique s (selected t)) T))).symm⟩⟩
end Curve05
