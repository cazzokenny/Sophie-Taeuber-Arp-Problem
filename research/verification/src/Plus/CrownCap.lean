import Plus.CrownBridge
open Std Lean.Grind
namespace Exchange37
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
def Cap (m x : Rat) := -m≤x ∧ x≤m
def Lattice (x : Rat) := ∃z : Int,x=z
def Boxed (m x : Rat) := Cap m x ∧ Lattice x

variable {m n x y : Rat}
theorem Cap.pos (h : Cap m x) : 0≤m := by unfold Cap at h;grind
theorem Cap.add (h : Cap m x) (k : Cap n y) : Cap (m+n) (x+y) := by
  unfold Cap at *;grind
theorem Cap.sub (h : Cap m x) (k : Cap n y) : Cap (m+n) (x-y) := by
  unfold Cap at *;grind
theorem Cap.mul (h : Cap m x) (k : Cap n y) : Cap (m*n) (x*y) := by
  have a := OrderedRing.mul_le_mul_of_nonneg_left k.1 h.pos
  have b := OrderedRing.mul_le_mul_of_nonneg_left k.2 h.pos
  by_cases c : 0≤y
  · have v := OrderedRing.mul_le_mul_of_nonneg_right h.1 c
    have u := OrderedRing.mul_le_mul_of_nonneg_right h.2 c
    unfold Cap;grind
  have d : 0≤ -y := by grind
  have v := OrderedRing.mul_le_mul_of_nonneg_right h.1 d
  have u := OrderedRing.mul_le_mul_of_nonneg_right h.2 d
  unfold Cap;grind
theorem Cap.up (h : Cap m x) (l : m≤n) : Cap n x := by unfold Cap at *;grind
theorem Cap.zero : Cap 0 0 := by unfold Cap;decide

theorem Lattice.add (h : Lattice x) (k : Lattice y) : Lattice (x+y) := by
  obtain ⟨a,rfl⟩ := h;obtain ⟨b,rfl⟩ := k
  exact ⟨a+b,(Rat.intCast_add _ _).symm⟩
theorem Lattice.sub (h : Lattice x) (k : Lattice y) : Lattice (x-y) := by
  obtain ⟨a,rfl⟩ := h;obtain ⟨b,rfl⟩ := k
  exact ⟨a-b,by grind⟩
theorem Lattice.mul (h : Lattice x) (k : Lattice y) : Lattice (x*y) := by
  obtain ⟨a,rfl⟩ := h;obtain ⟨b,rfl⟩ := k
  exact ⟨a*b,(Rat.intCast_mul _ _).symm⟩

theorem Boxed.add (h : Boxed m x) (k : Boxed n y) : Boxed (m+n) (x+y) :=
  ⟨h.1.add k.1,h.2.add k.2⟩
theorem Boxed.sub (h : Boxed m x) (k : Boxed n y) : Boxed (m+n) (x-y) :=
  ⟨h.1.sub k.1,h.2.sub k.2⟩
theorem Boxed.mul (h : Boxed m x) (k : Boxed n y) : Boxed (m*n) (x*y) :=
  ⟨h.1.mul k.1,h.2.mul k.2⟩
theorem Boxed.up (h : Boxed m x) (l : m≤n) : Boxed n x := ⟨h.1.up l,h.2⟩
theorem Boxed.zero : Boxed 0 0 := ⟨Cap.zero,0,by decide⟩
end Exchange37
