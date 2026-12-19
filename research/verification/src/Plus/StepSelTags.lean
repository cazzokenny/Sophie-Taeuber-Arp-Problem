import Plus.StepSelInfinity
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {K : Type} [Field K] [Domain K] {a b c d x y z : K}

def Allows (a x : K) := x=0 ∨ Same a x

omit [Domain K] in
theorem allowsIff : Allows a x ↔ ∃ u,a*(u*u)=x := by
  constructor
  · rintro (h|⟨u,_,g⟩)
    · exact ⟨0,by grind⟩
    exact ⟨u,g⟩
  rintro ⟨u,h⟩
  by_cases e : u=0
  · exact .inl (by grind)
  exact .inr ⟨u,e,h⟩

theorem Same.turn (h : Same (a*b) c) (k : b≠0) : Same (b*c) a := by
  have g := (Same.refl b).mul h.rev
  rw [show b*(a*b)=b*b*a by grind] at g
  have t := (Same.double k).mul (Same.refl a)
  rw [show 1*a=a by grind] at t
  exact g.chain t

theorem Same.switch (h : Same (a*b) c) (k : a≠0) : Same (a*c) b := by
  rw [show a*b=b*a by grind] at h
  exact h.turn k

theorem Same.toSquare (h : Same a b) (k : a≠0) : Same (a*b) 1 :=
  ((Same.refl a).mul h.rev).chain (Same.double k)

theorem Same.fromSquare (h : Same (a*b) 1) (k : b≠0) : Same a b := by
  have u := h.chain (Same.double k).rev
  rw [show a*b=b*a by grind] at u
  exact Same.drop k u

theorem patchLeft (k : b≠0) (h : Same (a*b) c) (l : y≠0) (r : z≠0) :
    Same a (y*z) ∧ Same b y ↔ Allows a 0 ∧ Allows b y ∧ Allows c z := by
  constructor
  · rintro ⟨u,v⟩
    have g := (h.turn k).chain u
    have w := ((v.mul (Same.refl c)).rev).chain g
    exact ⟨.inl rfl,.inr v,.inr (Same.drop l w)⟩
  rintro ⟨_,w,t⟩
  have v := w.resolve_left l
  exact ⟨(h.turn k).rev.chain (v.mul (t.resolve_left r)),v⟩

theorem patchRegular (h : Same (a*b) c) (l : x≠0) (r : y≠0) (e : z≠0 → Same (x*y) z) :
    Same a x ∧ Same b y ↔ Allows a x ∧ Allows b y ∧ Allows c z := by
  constructor
  · rintro ⟨u,v⟩
    refine ⟨.inr u,.inr v,?_⟩
    by_cases k : z=0
    · exact .inl k
    exact .inr (h.rev.chain ((u.mul v).chain (e k)))
  exact fun t => ⟨t.1.resolve_left l,t.2.1.resolve_left r⟩
end Sel05
