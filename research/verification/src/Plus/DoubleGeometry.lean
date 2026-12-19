import Plus.DoubleForm
open Poly Contact Peel
namespace Fork
set_option maxHeartbeats 1600000
variable {k i j w : Nat} {h u v : Rat}
theorem noMiddle (f : Junction.Free k) (a : Fit k h u v i j w)
    (b : Domain h u v) (d : h<u) (y : v≤h) : False := by
  obtain ⟨h1,h2,g1,g2,g3⟩ := b
  have z (q : Nat) (p : IsPrime q) : O q v := by
    obtain ⟨l,_,t,_,r⟩ := Fit.localized f a p
    have rv : soft q (v*(v+1-h)) := by
      apply r.change
      apply canc (show (0:Rat)<2 by grind)
      rw [Rat.div_mul_cancel (by grind)]
      unfold tip;rw [show max (v-h) 0=0 by grind,show max (v-1) 0=0 by grind];grind
    have e : roof h u v=2*h+2*h^2-2*u*h-v^2 := by
      unfold roof;rw [show max (u-h) 0=u-h by grind,show max (v-h) 0=0 by grind];grind
    by_cases s : u≤1
    · apply second (X:=1+u) p _ t rv (by rw [e];grind)
      apply (l.add (mild (oneO q))).change
      unfold tip;rw [show max (u-h) 0=u-h by grind,show max (u-1) 0=0 by grind];grind
    apply third p l t rv
    rw [e];unfold tip
    rw [show max (u-h) 0=u-h by grind,show max (u-1) 0=u-1 by grind];grind
  obtain ⟨n,e⟩ := Thin.whole g1 z
  have r := Rat.natCast_pos.mp (show 0<(n:Rat) by grind)
  have m := Rat.natCast_lt_natCast.mp (show (n:Rat)<↑(1:Nat) by simp;grind)
  omega

theorem largeBranch (f : Junction.Free k) (a : Fit k h u v i j w)
    (b : Domain h u v) (d : h<v) : 7*h=3 ∧ 7*u=4 ∧ 7*v=4 := by
  obtain ⟨h1,h2,g1,g2,g3⟩ := b
  have z (q : Nat) (p : IsPrime q) :
      O q (7*h) ∧ O q (1+u+h) ∧ O q (1+v+h) := by
    obtain ⟨l,r,t,_⟩ := Fit.localized f a p
    apply twoSigns p
    · apply (l.add (mild (oneO q))).change
      unfold tip;rw [show max (u-h) 0=u-h by grind,show max (u-1) 0=0 by grind];grind
    · apply (r.add (mild (oneO q))).change
      unfold tip;rw [show max (v-h) 0=v-h by grind,show max (v-1) 0=0 by grind];grind
    apply t.change
    unfold roof;rw [show max (u-h) 0=u-h by grind,show max (v-h) 0=v-h by grind];grind
  have two (x : Rat) (l : 1<x) (r : x<3) (j : ∀ q, IsPrime q → O q x) : x=2 := by
    obtain ⟨n,e⟩ := Thin.whole (by grind : 0<x) j
    have p : 1<n := Rat.natCast_lt_natCast.mp (by simp;grind)
    have t : n<3 := Rat.natCast_lt_natCast.mp (by rw [Rat.natCast_ofNat];grind)
    rw [show n=2 by omega] at e;simpa using e
  have r := two (1+u+h) (by grind) (by grind) (fun q p => (z q p).2.1)
  have s := two (1+v+h) (by grind) (by grind) (fun q p => (z q p).2.2)
  obtain ⟨n,e⟩ := Thin.whole (show 0<7*h by grind) (fun q p => (z q p).1)
  have m : 2<n := Rat.natCast_lt_natCast.mp (by rw [Rat.natCast_ofNat];grind)
  have t : n<4 := Rat.natCast_lt_natCast.mp (by rw [Rat.natCast_ofNat];grind)
  rw [show n=3 by omega,Rat.natCast_ofNat] at e;grind
end Fork
