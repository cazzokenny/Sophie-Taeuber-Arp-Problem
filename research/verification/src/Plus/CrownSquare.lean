import Plus.CrownElim
open Std Lean.Grind LinearProof
namespace Perim08
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]
open Poly.Spectrum
variable (a : Atlas)
def Atlas.system (x : Nat → K) := cut a.net.tiles (a.per (a.net.expand x))

theorem Atlas.per_lin : lin (a.per (K:=K)) := by
  intro x y c i
  exact Face.per_lin _ x y c

theorem Atlas.linear : lin (a.system (K:=K)) := by
  intro u v c i
  unfold system
  rw [show a.net.expand (plus u c v)=plus (a.net.expand u) c (a.net.expand v)
    from funext (a.net.expand_lin u v c)]
  rw [show a.per (plus (a.net.expand u) c (a.net.expand v))=
    plus (a.per (a.net.expand u)) c (a.per (a.net.expand v))
    from funext (a.per_lin _ _ c)]
  exact cut_lin _ _ _ _ _

theorem Atlas.allowed {d} (x : Nat → K) (h : ∀i,Coeff d (x i)) (i) :
    Coeff d (a.system x i) := by
  unfold system cut
  split
  · exact ((a.face i).allowed (a.net.integral h)).1
  exact .zero

theorem Atlas.maps (x : Nat → K) (_ : onSet a.net.free x) : onSet a.net.tiles (a.system x) :=
  cut_on _ _

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem Atlas.kernel (m : a.fits K) (x : Nat → K) (u : onSet a.net.free x)
    (h : ∀i,a.system x i=0) : ∀i,x i=0 := by
  have v := a.injectiveZero m (a.net.expands x) fun i hi => by
    simpa only [system,cut,if_pos hi] using h i
  intro i
  by_cases w : i∈a.net.free
  · exact (a.net.reads _ i w).symm.trans (v i)
  exact u _ w

theorem Atlas.same (m : a.fits K) {x y : Nat → K} (hx : onSet a.net.free x)
    (hy : onSet a.net.free y) (h : a.system x=a.system y) : x=y := by
  have s : onSet a.net.free (plus x (-1) y) := by
    intro i w;unfold plus;rw [hx i w,hy i w];grind
  have z := a.kernel m _ s (fun i => by rw [a.linear,h];grind)
  funext i;have t := z i;unfold plus at t;grind

theorem Atlas.surj (m : a.fits K) (y : Nat → K) (h : onSet a.net.tiles y) :
    ∃ x, onSet a.net.free x ∧ a.system x=y :=
  eliminate _ _ a.net.coordinates.1 a.net.faceOnce a.net.coordinates.2.1
    a.system a.linear a.maps (a.kernel m) y h

theorem Atlas.ratSurj (m : a.fits K) (y : Nat → K) (h : onSet a.net.tiles y)
    (r : ∀i,Coeff true (y i)) : ∃ x, onSet a.net.free x ∧
      (∀i,Coeff true (x i)) ∧ a.system x=y :=
  rational_eliminate _ _ a.net.coordinates.1 a.net.faceOnce a.net.coordinates.2.1
    a.system a.linear a.allowed a.maps (a.kernel m) y h r
end Perim08
