import Plus.Step68Marks
namespace Chain68
open Count68
set_option maxHeartbeats 2500000
abbrev Code := Nat × Nat × Nat
def codes (n : Nat) (flat : Bool) : List Code :=
  ((List.range n).flatMap fun i => (List.range n).flatMap fun j =>
    (List.range n).map fun k => (i,j,k)).filter fun (i,j,k) =>
      decide (i≤j ∧ i≤k ∧ 0<j+k ∧ (flat=true → i=0))

theorem counts :
    (codes 4 false).length=29 ∧ (codes 4 true).length=15 ∧
    (codes 13 false).length=818 ∧ (codes 13 true).length=168 := by decide +kernel

def encode (l : List Rat) (s : Shape) : Code := (rank l s.u,rank l s.v,rank l s.w)

def palette (l : List Rat) (A : Rat) (flat : Bool) (s : Shape) :=
  s.valid A ∧ s.u∈l ∧ s.v∈l ∧ s.w∈l ∧ (flat=true → s.u=0)
variable {l : List Rat} {A : Rat} {flat : Bool} {s t : Shape} {n : Nat}

theorem encode_mem (z : 0∈l) (p : ∀ x∈l, 0≤x) (h : l.length≤n)
    (a : palette l A flat s) : encode l s ∈ codes n flat := by
  obtain ⟨v,u,j,k,e⟩ := a
  have zero : rank l 0=0 := by
    unfold rank
    rw [List.filter_eq_nil_iff.mpr (by intro x w;have := p x w;simp;grind)];rfl
  have g := Shape.pos v
  have f : 0<rank l s.v+rank l s.w := by
    by_cases b : 0<s.v
    · have := strict z b;omega
    have := strict z (show 0<s.w by grind);omega
  unfold codes encode
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_of_lt_of_le (smaller u) h),
    List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_of_lt_of_le (smaller j) h),
    List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_of_lt_of_le (smaller k) h),rfl⟩⟩⟩,?_⟩
  exact decide_eq_true ⟨monotone u v.2.1,monotone u v.2.2.1,f,fun m => by rw [e m,zero]⟩

theorem separate (a : palette l A flat s) (b : palette l A flat t)
    (e : encode l s=encode l t) : s=t := by
  simp only [encode,Prod.mk.injEq] at e
  exact Shape.determine a.1 b.1 (inject a.2.1 b.2.1 e.1)
    (inject a.2.2.1 b.2.2.1 e.2.1) (inject a.2.2.2.1 b.2.2.2.1 e.2.2)

theorem paletteBound {xs : List Shape} (z : 0∈l) (p : ∀ x∈l, 0≤x) (h : l.length≤n)
    (a : ∀ x∈xs, palette l A flat x) :
    card xs≤(codes n flat).length := by
  have j : card xs=card (xs.map (encode l)) := by
    have eq := Count68.invariant (s:=xs) (f:=id) (g:=encode l) (by
      intro x u y v
      exact ⟨fun e => by rw [show x=y from e],separate (a _ u) (a _ v)⟩)
    simpa using eq
  rw [j]
  exact Nat.le_trans (incl (by
    intro i m
    obtain ⟨x,r,hx⟩ := List.mem_map.mp m
    exact hx ▸ encode_mem z p h (a _ r))) (bound _)
end Chain68
