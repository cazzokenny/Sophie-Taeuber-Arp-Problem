import Plus.Step68Cube
namespace Frame68
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
theorem properCount : colourings.length=114 ∧ colourings.Nodup := by decide +kernel
theorem histogram : count 1 0=6 ∧ count 2 3=48 ∧ count 2 4=36 ∧ count 3 6=24 :=
  by decide +kernel
theorem checked : colourings.all control=true := by decide +kernel
theorem spanCases {z : Cube Nat} (p : proper z) :
    consistent z=true ∧
    ((span z≤2 ∧ (z.l.flat=true ∨ z.r.flat=true)) ∨
      (span z=3 ∧ z.l.flat=false ∧ z.r.flat=false ∧
      (distances (heights z).l (heights z).r=true ∨
       distances (heights z).r (heights z).l=true))) := by
  have h := List.all_eq_true.mp checked z ((exhaustive z).mpr p)
  unfold control at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  refine ⟨h.1,?_⟩
  have t := h.2
  split at t
  · rw [Bool.or_eq_true] at t;exact .inl ⟨by assumption,t⟩
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',Bool.or_eq_false_iff,
    Bool.or_eq_true] at t
  exact .inr ⟨t.1.1,t.1.2.1,t.1.2.2,t.2⟩
end Frame68
