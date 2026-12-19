import Plus.StepSelSigns
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {K : Type} [Field K] [Domain K] {a b c d : K}

def Same (a b : K) := ∃ s : K,s≠0 ∧ a*(s*s)=b

theorem Same.refl (a : K) : Same a a := ⟨1,oneNZ _,by grind⟩
theorem Same.rev (h : Same a b) : Same b a := by
  obtain ⟨s,l,rfl⟩ := h
  obtain ⟨t,u⟩ := solveK l 1
  exact ⟨t,fun e => oneNZ K (by grind),by grind⟩
theorem Same.chain (h : Same a b) (k : Same b c) : Same a c := by
  obtain ⟨s,l,rfl⟩ := h
  obtain ⟨t,g,rfl⟩ := k
  exact ⟨s*t,Domain.prod l g,by grind⟩
theorem Same.mul (h : Same a b) (k : Same c d) : Same (a*c) (b*d) := by
  obtain ⟨s,l,rfl⟩ := h
  obtain ⟨t,g,rfl⟩ := k
  exact ⟨s*t,Domain.prod l g,by grind⟩
theorem Same.double (u : a≠0) : Same (a*a) 1 :=
  (show Same 1 (a*a) from ⟨a,u,by grind⟩).rev
theorem Same.drop (l : c≠0) (h : Same (c*a) (c*b)) : Same a b := by
  obtain ⟨s,k,w⟩ := h
  exact ⟨s,k,cancel l (by grind)⟩
theorem Same.nz (h : Same a b) (l : a≠0) : b≠0 := by
  obtain ⟨s,k,rfl⟩ := h;exact Domain.prod l (Domain.prod k k)
theorem Same.triple (l : c≠0) (h : Same (a*b*c) 1) : Same (a*b) c := by
  apply Same.drop l
  rw [show c*(a*b)=a*b*c by grind]
  exact h.chain (Same.double l).rev
theorem Same.finish (l : c≠0) (h : Same (a*b) c) : Same (a*b*c) 1 :=
  (h.mul (Same.refl _)).chain (Same.double l)
theorem twoNZ (K : Type) [CommRing K] [Domain K] : (2:K)≠0 := by
  have := castNZ K (by decide : (2:Int)≠0);grind
theorem opposite {x : K} (h : x= -x) : x=0 := (noZero (show 2*x=0 by grind)).resolve_left (twoNZ K)
theorem choiceSq {x y : K} (h : x*x=y*y) : x=y ∨ x= -y := by
  have := noZero (show (x-y)*(x+y)=0 by grind)
  grind
end Sel05
