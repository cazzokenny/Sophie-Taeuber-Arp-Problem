import Plus.CrownDiagonal
open Std Lean.Grind
open Exchange37
namespace Boundary36
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
open Poly.Spectrum
/-- Signs are absorbed by ordering the two incident weights. -/
structure Jump (D : Int) where
  left : Int
  right : Int
  range : -(D)≤left-right ∧ left-right≤D

def Jump.delta {D} (a : Jump D) := ((a.left-a.right:Int):Rat)

theorem Jump.bound {D} (a : Jump D) : Boxed D a.delta := by
  refine ⟨⟨?_,Rat.intCast_le_intCast.mpr a.range.2⟩,_,rfl⟩
  rw [←Rat.intCast_neg];exact Rat.intCast_le_intCast.mpr a.range.1

structure Span where
  lo : Rat
  hi : Rat

def Touch (x y : Span) (z : Rat) :=
  ((z=x.lo ∨ z=x.hi) ∧ y.lo≤z ∧ z≤y.hi) ∨
  ((z=y.lo ∨ z=y.hi) ∧ x.lo≤z ∧ z≤x.hi)

theorem extrema {x y : Span} {z} (h : Touch x y z) :
    z=(if x.lo≤y.lo then y.lo else x.lo) ∨ z=(if x.hi≤y.hi then x.hi else y.hi) := by
  unfold Touch at h
  split <;> split <;> grind

def EndSum (D : Int) (x : Rat) :=
  ∃ l : List (Jump D), l.length≤2 ∧ total Jump.delta l=x

/-- Projected contact levels are distinct in the resolved incidence.
    Each contact occurs at an endpoint of one interval on the other. -/
def Overlap (D : Int) (x : Rat) :=
  ∃ (u v : Span) (l : List (Rat × Jump D)),
    (l.map Prod.fst).Nodup ∧ (∀j∈l,Touch u v j.1) ∧
      total Jump.delta (l.map Prod.snd)=x

theorem Overlap.ends {D x} (h : Overlap D x) : EndSum D x := by
  obtain ⟨u,v,l,n,t,s⟩ := h
  refine ⟨_,?_,s⟩
  rw [List.length_map]
  cases l with
  | nil => simp
  | cons a l =>
    cases l with
    | nil => simp
    | cons b l =>
      cases l with
      | nil => simp
      | cons c l =>
        have x := extrema (t a (by simp))
        have y := extrema (t b (by simp))
        have z := extrema (t c (by simp))
        simp only [List.map_cons,List.nodup_cons,List.mem_cons] at n
        grind

theorem EndSum.bound {D x} (h : EndSum D x) (u : 0≤D) : Boxed (2*D) x := by
  have p : 0≤(D:Rat) := Rat.intCast_nonneg.mpr u
  obtain ⟨l,e,rfl⟩ := h
  cases l with
  | nil => exact Boxed.zero.up (by grind)
  | cons a l =>
    cases l with
    | nil => exact (a.bound.add Boxed.zero).up (by grind)
    | cons b l =>
      have z : l=[] := by simp at e;exact e
      subst l
      exact (a.bound.add (b.bound.add Boxed.zero)).up (by grind)
end Boundary36
