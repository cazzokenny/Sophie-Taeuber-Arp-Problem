import Plus.StepLawCover
namespace Curve05
set_option maxHeartbeats 900000
variable {α : Type} {m n : Nat}

/-- A cardinality witness lists every element exactly once. -/
def Order (α : Type) (n : Nat) : Prop :=
  ∃ xs : List α, xs.Nodup ∧ xs.length=n ∧ ∀ a : α, a∈xs

theorem thin (xs : List α) :
    ∃ ys : List α, ys.Nodup ∧ ys.length≤xs.length ∧ ∀ a∈xs, a∈ys := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons a xs ih =>
    obtain ⟨ys,h,l,k⟩ := ih
    by_cases d : a∈ys
    · exact ⟨ys,h,Nat.le_succ_of_le l,by
        intro b f
        rcases List.mem_cons.mp f with rfl|e
        · exact d
        exact k _ e⟩
    refine ⟨a::ys,List.nodup_cons.mpr ⟨d,h⟩,Nat.succ_le_succ l,?_⟩
    intro b f
    rcases List.mem_cons.mp f with rfl|e
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (k _ e)

theorem shorter (xs ys : List α) (d : xs.Nodup) (k : ∀ a∈xs,a∈ys) :
    xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨u,v,rfl⟩ := List.append_of_mem (k _ List.mem_cons_self)
    have n := List.nodup_cons.mp d
    have f (b : α) (e : b∈xs) : b∈u++v := by
      have k' := k b (List.mem_cons_of_mem _ e)
      have ne : b≠a := fun h => n.1 (h ▸ e)
      simpa [ne] using k'
    have t := ih _ n.2 f
    simp only [List.length_cons,List.length_append] at t ⊢
    omega

theorem Order.lower (g : Order α n) (xs : List α) (h : xs.Nodup) : xs.length≤n := by
  obtain ⟨ys,_,rfl,d⟩ := g
  exact shorter _ _ h (fun a _ => d a)

theorem Order.unique (g : Order α n) (f : Order α m) : n=m := by
  obtain ⟨xs,d,rfl,k⟩ := g
  obtain ⟨ys,h,rfl,u⟩ := f
  exact Nat.le_antisymm (shorter _ _ d (fun a _ => u a)) (shorter _ _ h (fun a _ => k a))

theorem countCover {xs : List α} (h : ∀ a : α, a∈xs) : ∃ n, Order α n ∧ n≤xs.length := by
  obtain ⟨ys,d,l,k⟩ := thin xs
  exact ⟨_,⟨ys,d,rfl,fun a => k a (h a)⟩,l⟩
end Curve05
