import Plus.TwinBoundary
open Poly Poly.Edge Contact Fork
namespace Two20
set_option maxHeartbeats 3400000
set_option linter.unusedSectionVars false
variable {p : Nat} {x y z a b c d : Rat}

variable {s : Int} {ps : List Box} {q C D : Box} {i : Axis}

theorem rowProduct (r : Rat) (q : Box) :
    (row r q).u*(row r q).h+(row r q).v*((row r q).hi+(row r q).lo) =
      (J id q:Rat)*r^2 := by
  simp only [row,Row.h,upper,lower,J,id,Rat.intCast_sub,Rat.intCast_mul];grind

theorem asSlab (g : EqualGrid s p ps) (f : q∈ps) (a : para q) (i : Axis) :
    slab p (tile s q i) ∨ (∀ w,score w (tile s q i)=0) := by
  obtain ⟨h,k⟩ := parValues (number i) q (g.ok _ f) a
  have e := difference s q i
  have z : delta s q=0 := by simp [delta,h]
  rw [z] at e
  have v : (tile s q i).v=0 := by split at e <;> grind
  have t : (tile s q i).u*(tile s q i).h=(M (number i) q:Rat)*((s:Rat)⁻¹)^2 := by
    have r := rowProduct (s:Rat)⁻¹ (axes (number i) q)
    unfold tile at v ⊢;unfold M;rw [v] at r;grind
  rcases k with k|k
  · right
    rw [k,Rat.intCast_zero] at t
    have m := (goodTile g f).pos i
    have r := Rat.mul_eq_zero.mp (show (tile s q i).u*(tile s q i).h=0 by grind)
    intro w;unfold score;grind
  left;refine ⟨v,?_⟩
  have y := normalizedArea g f
  rw [←k,Rat.intCast_mul,Rat.intCast_ofNat] at y
  rw [t];grind

theorem trackSlabs (g : EqualGrid s p ps) (i : Axis) (L : List Box) (f : ∀ q∈L,q∈ps) :
    ∃ T : List Row, (∀ z∈T,slab p z) ∧
      (∀ z∈L,para z → score id (tile s z i)≠0 → tile s z i∈T) ∧ ∀ w,
      total L (fun q => score w (tile s q i))=
      total (exceptions L) (fun q => score w (tile s q i))+total T (score w) := by
  induction L with
  | nil =>
    exact ⟨[],by simp,by simp,fun _ => by simp [exceptions,nil];grind⟩
  | cons q L ih =>
    rw [List.forall_mem_cons] at f
    obtain ⟨T,c,track,e⟩ := ih f.2
    by_cases a : para q
    · have m : exceptions (q::L)=exceptions L := by simp [exceptions,a]
      rcases asSlab g f.1 a i with h|h
      · refine ⟨tile s q i::T, List.forall_mem_cons.mpr ⟨h,c⟩,?_,?_⟩
        · intro z fz az t;rcases List.mem_cons.mp fz with rfl|k
          · exact List.mem_cons_self
          exact List.mem_cons_of_mem _ (track z k az t)
        intro w;rw [cons,m,cons,e w];grind
      refine ⟨T,c,?_,?_⟩
      · rw [List.forall_mem_cons];exact ⟨fun _ t => False.elim (t (h id)),track⟩
      intro w;rw [cons,m,e w,h w];grind
    have m : exceptions (q::L)=q::exceptions L := by simp [exceptions,a]
    refine ⟨T,c,?_,?_⟩
    · rw [List.forall_mem_cons];exact ⟨fun pa _ => False.elim (a pa),track⟩
    intro w;rw [cons,m,cons,e w];grind

theorem gridBalance (g : EqualGrid s p ps) (e : exceptions ps=[C,D]) :
    Balance p (tile s C) (tile s D) := by
  intro i
  obtain ⟨T,f,_,w⟩ := trackSlabs g i ps (fun _ h => h)
  refine ⟨T,f,?_⟩
  intro k
  have h := w k
  rw [allWeights g,e,cons,cons,nil] at h;grind
end Two20
