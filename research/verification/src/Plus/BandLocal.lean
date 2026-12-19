import Plus.BandCounts
namespace Band
set_option maxHeartbeats 1700000
variable {α β : Type}

/-- Directed whole-edge incidences are available at both ends.
    Connectedness is used in cut form. -/
structure Graph (α β : Type) where
  shape : α → β
  edge : α → α → Prop
  connected : ∀ U : α → Prop, (∃ a,U a) → (∃ b,¬U b) → ∃ a b,U a ∧ ¬U b ∧ edge a b
  classes : List β
  different : classes.Nodup
  witnessed : ∀ s∈classes,∃ a,shape a=s

theorem localCount (g : Graph α β) (bad : List α)
    (H : ∀ a, a∉bad → ∀ b, g.edge a b → g.shape a=g.shape b) :
    g.classes.length≤bad.length+1 := by
  by_cases e : ∃ _a : α, True
  · obtain ⟨a,_⟩ := e
    have s : ∀ y∈g.classes, y∈g.shape a::bad.map g.shape := by
      intro y h
      by_cases t : g.shape a=y
      · exact List.mem_cons.mpr (.inl t.symm)
      obtain ⟨u,v,L,R,E⟩ := g.connected (fun z => g.shape z=y) (g.witnessed y h) ⟨a,t⟩
      have m : u∈bad := by
        by_cases k : u∈bad
        · exact k
        exact False.elim (R ((H u k v E).symm.trans L))
      exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨u,m,L⟩))
    simpa using sublistBound g.different s
  have h : g.classes=[] := by
    have z := g.witnessed
    cases eq : g.classes with
    | nil => rfl
    | cons x xs =>
      exact False.elim (by apply e;obtain ⟨a,_⟩ := z x (by rw [eq];simp);exact ⟨a,trivial⟩)
  simp [h]

/-- Integer units are obtained by clearing a common denominator of the
    finite rational excesses. Each row below belongs to one expensive origin. -/
theorem markov (xs : List α) (cost : α → Nat) (scale T : Nat) (t : 0<scale)
    (high : ∀ x∈xs, scale≤T*cost x) {B : Nat} (budget : (xs.map cost).sum≤scale*B) :
    xs.length≤T*B := by
  have m (ys : List α) (h : ∀ x∈ys,scale≤T*cost x) :
      scale*ys.length≤T*(ys.map cost).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.forall_mem_cons] at h
      have := ih h.2
      rw [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_add,Nat.mul_one]
      omega
  apply Nat.le_of_mul_le_mul_left _ t
  have := Nat.le_trans (m xs high) (Nat.mul_le_mul_left T budget)
  rwa [Nat.mul_left_comm T scale B] at this
#print axioms localCount
end Band
