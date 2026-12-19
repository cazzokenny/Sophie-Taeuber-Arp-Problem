import Plus.StepSelFraction
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000

namespace Frac
variable {R : Type} [CommRing R] [Domain R]

instance : CommRing (Frac R) := by
  apply makeRing
  · intro x y z
    obtain ⟨_,_,_,rfl⟩ := rep x
    obtain ⟨_,_,_,rfl⟩ := rep y
    obtain ⟨_,_,_,rfl⟩ := rep z
    simp only [add,eq] <;> grind
  · intro x y
    obtain ⟨_,_,_,rfl⟩ := rep x
    obtain ⟨_,_,_,rfl⟩ := rep y
    simp only [add,eq] <;> grind
  · intro x
    obtain ⟨_,_,_,rfl⟩ := rep x
    simp only [cast,add,eq] <;> grind
  · intro x
    obtain ⟨_,_,_,rfl⟩ := rep x
    simp only [cast,add,neg,eq] <;> grind
  · intro x y z
    obtain ⟨_,_,_,rfl⟩ := rep x
    obtain ⟨_,_,_,rfl⟩ := rep y
    obtain ⟨_,_,_,rfl⟩ := rep z
    simp only [mul,eq] <;> grind
  · intro x y
    obtain ⟨_,_,_,rfl⟩ := rep x
    obtain ⟨_,_,_,rfl⟩ := rep y
    simp only [mul,eq] <;> grind
  · intro x
    obtain ⟨_,_,_,rfl⟩ := rep x
    simp only [cast,mul,eq] <;> grind
  · intro x
    obtain ⟨_,_,_,rfl⟩ := rep x
    simp only [cast,mul,eq] <;> grind
  · intro x y z
    obtain ⟨_,_,_,rfl⟩ := rep x
    obtain ⟨_,_,_,rfl⟩ := rep y
    obtain ⟨_,_,_,rfl⟩ := rep z
    simp only [add,mul,eq] <;> grind
  · intro n
    simp only [cast,add,eq] <;> grind
  · intro n
    simp only [cast,neg,eq] <;> grind

def incl (x : R) : Frac R := frac x 1 (oneNZ _)

theorem inj {a b : R} (h : incl a=incl b) : a=b := by
  have v := eq.mp h;grind
theorem incZ : incl (0:R)=0 := by
  change incl (0:R)=frac ((0:Int):R) 1 _
  apply eq.mpr;grind
theorem incO : incl (1:R)=1 := by
  change incl (1:R)=frac ((1:Int):R) 1 _
  apply eq.mpr;grind
theorem incA (x y : R) : incl (x+y)=incl x+incl y := by
  unfold incl;rw [add,eq];grind
theorem incM (x y : R) : incl (x*y)=incl x*incl y := by
  unfold incl;rw [mul,eq];grind
theorem nonzero {x : R} (h : x≠0) : incl x≠0 := by
  rw [←incZ];exact fun e => h (inj e)

theorem denom (x : Frac R) : ∃ a b : R, b≠0 ∧ x*incl b=incl a := by
  obtain ⟨a,b,h,rfl⟩ := rep x
  refine ⟨a,b,h,?_⟩
  unfold incl;rw [mul,eq];grind

theorem inverse {x : Frac R} (h : x≠0) : ∃ y,x*y=1 := by
  obtain ⟨a,b,k,rfl⟩ := rep x
  have g : a≠0 := by
    intro e;apply h;rw [←incZ];apply eq.mpr;grind
  refine ⟨frac b a g,?_⟩
  rw [mul,←incO];apply eq.mpr;grind

instance : Domain (Frac R) where
  inj := fun e => Domain.inj (inj e)
  prod := by
    intro x y u v e
    obtain ⟨z,g⟩ := inverse u
    apply v;grind
end Frac
end Sel05
