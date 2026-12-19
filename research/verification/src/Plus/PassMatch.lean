import Plus.PassBoundary
open Poly Poly.Edge Contact Fork
open Two20
open Rail20
namespace Path20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w : Int} {ps : List Box} {q C D : Box}

variable (H : Data p s k ps C D)
include H

theorem between (l : -s≤a) (d : a<b) (r : b≤s) (h : Clear C D a b)
    (f : Reg p s a) (g : Reg p s b) :
    high ps s a s=low ps s b s ∧ ∀ i,0≤i → i<high ps s a s →
    ∃ x z,Slot s (high ps s a) i x ∧ Slot s (low ps s b) i z ∧
      z≤x ∧ x≤z+(b-a) ∧ Reg p s (z-x) := by
  rw [high,low,if_neg (by omega),if_neg (by omega)]
  refine ⟨sameCount H l d r h,?_⟩
  intro i j k
  obtain ⟨x,u⟩ := (rows H a).1.existsSlot j k H.g.side
  obtain ⟨z,o,v,w,t⟩ := travel H l d r h f g u
  exact ⟨x,z,u,o,v,w,t⟩

def topRank (ps : List Box) (s : Int) (C : Box) := high ps s C.d C.a
def baseRank (ps : List Box) (s k : Int) (D : Box) := low ps s D.c (D.b-k)

omit H in
theorem negative (a : Reg p s (-k)) : Reg p s k := by
  exact (O.neg a).change (by rw [Rat.intCast_neg];grind)

theorem skipEq (a : Reg p s (skip k x i-skip k z i)) : (i<x ↔ i<z) := by
  have n := pole H
  have b : ¬Reg p s (-k) := fun y => n (negative y)
  unfold skip at a;split at a <;> split at a <;> grind

theorem removing (d : D.c<C.d) :
    topRank ps s C=baseRank ps s k D ∧ dx C D k≤s ∧ dz C D k≤s := by
  have h := bounds H;have u := H.cap.pos
  obtain ⟨o,v,_⟩ := regular H
  obtain ⟨f,g⟩ := thresholds H (by omega)
  obtain ⟨a,w⟩ := nearTop H (a:=C.d) (by omega) (by omega) (by omega) (by omega) o
  obtain ⟨b,t⟩ := nearBase H (a:=D.c) (by omega) (by omega) (by omega) (by omega) v
  obtain ⟨c,l⟩ := between H (by omega) d (by omega) (by intro n i j;omega) v o
  obtain ⟨p1,p2,p3⟩ := f.bounds;obtain ⟨q1,q2,q3⟩ := g.bounds
  have j (i : Int) (r : 0≤i) (m : i<s-k) :
      i<high ps s C.d C.a ↔ i<low ps s D.c (D.b-k) := by
    obtain ⟨x,z,e,n,_,_,y⟩ := l i r (by omega)
    have u := (w _ z (f.survives n)).2.2
    have v := (t _ x (g.survives e)).2.2
    apply skipEq H
    have k0 := add (add u y) v
    rw [show skip k (high ps s C.d C.a) i-skip k (low ps s D.c (D.b-k)) i=
      skip k (high ps s C.d C.a) i-z+(z-x)+(x-skip k (low ps s D.c (D.b-k)) i) by omega]
    exact k0
  have eq : high ps s C.d C.a=low ps s D.c (D.b-k) := by
    by_cases r : high ps s C.d C.a<low ps s D.c (D.b-k)
    · have := j _ p1 (by omega);omega
    by_cases m : low ps s D.c (D.b-k)<high ps s C.d C.a
    · have := j _ q1 (by omega);omega
    omega
  have i := w _ _ (f.removed (i:=high ps s C.d C.a) (by omega) (by omega))
  have z := t _ _ (g.removed (i:=low ps s D.c (D.b-k)) (by omega) (by omega))
  have := H.cap.top;have := H.cap.bottom
  unfold dx dz;exact ⟨eq,by omega,by omega⟩
end Path20
