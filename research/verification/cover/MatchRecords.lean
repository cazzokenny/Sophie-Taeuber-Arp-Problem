import CertifiedChoice
open Poly HalfNet Net45 Dual69 Polygon72 Search74 Rename79
namespace Canon92

set_option maxHeartbeats 2000000
variable {π : Word} {B : MapWords}

theorem turnFits {u v : Word} (t : act (name π) u=act id v) : fits π u v=true := by
  have d := turnSpin (u.map (name π))
  change spin (u.map (name π))=spin (v.map id) at t
  rw [List.map_id] at t
  rw [t] at d
  have h := (d.trans (turnSpin v).symm).edgesPerm
  unfold fits
  apply List.isPerm_iff.mpr
  rw [←edgesMap] at h
  exact h

/-- Repeated normalized words cause no ambiguity. Assign the target
records by position in the reordered list of distinct sites. -/
theorem assign {α : Type} [DecidableEq α] {xs : List α} (n : xs.Nodup)
    (e : xs.length=B.length) : ∃N : α → Word,xs.map N=B := by
  induction xs generalizing B with
  | nil => exact ⟨fun _ => [],by cases B <;> simp_all⟩
  | cons x xs ih =>
    cases B with
    | nil => simp at e
    | cons b l =>
      rw [List.length_cons,List.length_cons,Nat.succ.injEq] at e
      obtain ⟨u,q⟩ := List.nodup_cons.mp n
      obtain ⟨M,h⟩ := ih q e
      let f := fun a => if a=x then b else M a
      have g : xs.map f=xs.map M := List.map_congr_left fun a j =>
        if_neg (show a≠x from fun m => u (m ▸ j))
      exact ⟨f,by rw [List.map_cons,g,h];simp [f]⟩

theorem align {vs : List V} {M : V → Word} (h : vs.Nodup)
    (p : form (name π) (vs.map M)=form id B) :
    ∃(us : List V) (N : V → Word), us.Perm vs ∧ us.map N=B ∧ ∀v∈vs,fits π (M v) (N v)=true := by
  have l := arranged ((vs.map M).map (act (name π)))
  change (form (name π) (vs.map M)).Perm _ at l
  rw [p,List.map_map] at l
  have q := (arranged (B.map (act id))).symm.trans l
  obtain ⟨us,i,j⟩ := Transfer76.reorderMap q
  have r := List.Perm.nodup_iff i |>.mpr h
  have d := congrArg List.length j
  simp only [List.length_map] at d
  obtain ⟨N,a⟩ := assign r d
  refine ⟨us,N,i,a,?_⟩
  intro v m
  rw [←a,List.map_map] at j
  exact turnFits (List.map_inj_left.mp j _ (i.symm.subset m))

#print axioms align
end Canon92
