import Plus.LinkSides
open Poly Contact Fork
namespace Trident
set_option maxHeartbeats 1800000

/-- For a possible doubled area and its half, the only possible
denominator is the large prime p. Retain the precision needed at 2,3,7. -/
structure Small (q : Nat) (x : Rat) : Prop where
  base : soft q x
  exactAt : q=2 ∨ q=7 → O q x

variable {p q i : Nat} {x y a b c : Rat}

theorem small (h : O q x) : Small q x := ⟨mild h,fun _ => h⟩
theorem Small.change (f : Small q x) (e : x=y) : Small q y := e ▸ f
theorem Small.add (f : Small q x) (g : Small q y) : Small q (x+y) :=
  ⟨f.base.add g.base,fun t => (f.exactAt t).add (g.exactAt t)⟩
theorem Small.sub (f : Small q x) (g : Small q y) : Small q (x-y) :=
  ⟨f.base.sub g.base,fun t => (f.exactAt t).sub (g.exactAt t)⟩
theorem Small.mul (f : Small q x) (g : O q y) : Small q (x*y) :=
  ⟨f.base.mul g,fun t => (f.exactAt t).mul g⟩
theorem Small.neg (f : Small q x) : Small q (-x) :=
  ((small (O.zero q)).sub f).change (by grind)
theorem Small.cut (f : Small q (x*y)) (hq : IsPrime q) (u : ¬O q x) : O q y :=
  Fork.cut hq u f.base

theorem localize (hp : IsPrime p) (lp : 11≤p) (hq : IsPrime q)
    (f : Link.Fee p x) : Small q x := by
  refine ⟨f.softAt hp hq,?_⟩
  intro n
  obtain ⟨i,e⟩ := f
  exact Link.away hp hq (by omega) (i:=6*i) (by rw [Rat.natCast_mul,Rat.natCast_ofNat,e])

theorem half (hp : IsPrime p) (lp : 11≤p) (hq : IsPrime q)
    (f : Link.Fee p (2*x)) : Small q x := by
  obtain ⟨i,e⟩ := f
  refine ⟨fixed hq (Junction.primeFree hp) i (by rw [Rat.intCast_natCast];grind),?_⟩
  intro n
  exact Link.away hp hq (by omega) (i:=3*i) (by rw [Rat.natCast_mul,Rat.natCast_ofNat];grind)

theorem unit (hq : IsPrime q) (n : Nat) (u : ¬q∣n) (h : O q (n*x)) : O q x := by
  have t : 0<n := by
    by_cases z : n=0
    · simp [z] at u
    omega
  have v := Rat.natCast_pos.mpr t
  have f : O q ((n:Rat)⁻¹) :=
    ⟨n,t,Junction.cop hq u,1,by rw [Rat.intCast_one];exact Rat.inv_mul_cancel _ (by grind)⟩
  have := Rat.inv_mul_cancel n (show (n:Rat)≠0 by grind)
  exact (f.mul h).change (by grind)

theorem unit2 (hq : IsPrime q) (u : q≠2) (h : O q (2*x)) : O q x := by
  have := hq.1
  exact unit hq 2 (Junction.nondiv (by decide) (by omega)) (by simpa using h)

theorem unit3 (hq : IsPrime q) (u : q≠3) (h : O q (3*x)) : O q x := by
  have := hq.1
  apply unit hq 3 _ (by simpa using h)
  intro e
  have := Nat.le_of_dvd (by decide : 0<3) e
  rw [show q=2 by omega] at e;exact (by decide : ¬2∣3) e

theorem reducePole (hq : IsPrime q) (p0 : ¬O q x) (h : O q (x*y)) : O q (y/q) := by
  apply (h.mul (inv hq p0)).change
  rw [Rat.div_def,Rat.div_def]
  have := Rat.mul_inv_cancel x (nz p0)
  grind

theorem nonpole (hq : IsPrime q) (v : O q a) (z : soft q (x*(x+a))) : O q x := by
  by_cases p : O q x
  · exact p
  exact ((Fork.cut hq p z).sub v).change (by grind)

theorem tripleFactor (hq : IsPrime q) (v : O q a) (z : soft q (3*x*(x+a))) : O q x := by
  by_cases p : O q x
  · exact p
  have h : soft q (x*(3*(x+a))) := z.change (by grind)
  have j : O q (x+a) := by
    by_cases e : q=3
    · have t := cut3 hq p h e
      exact t.change (by have := Rat.div_mul_cancel (a:=3*(x+a)) (show (3:Rat)≠0 by grind);grind)
    exact unit3 hq e (Fork.cut hq p h)
  exact (j.sub v).change (by grind)

theorem nearSquare (f : Small q (x*(x-y))) (j : O q (x-y)) : Small q (x^2-y^2) :=
  ((f.mul (twoO q)).sub (small j.sq)).change (by grind)

theorem oneBetween (l : 0<x) (g : x<2) (h : ∀ q, IsPrime q → O q x) : x=1 := by
  obtain ⟨n,e⟩ := Thin.whole l h
  have a : 0<n := Rat.natCast_pos.mp (by grind)
  have b : n<2 := Rat.natCast_lt_natCast.mp (by rw [Rat.natCast_ofNat];grind)
  rw [show n=1 by omega] at e;simpa using e

theorem proper (hp : IsPrime p) (lp : 11≤p) (l : 0<i) (g : i<p)
    (e : p*x=6*(i:Rat)) : ¬O p x := by
  intro z
  have w : (p:Rat)*x=↑(6*i:Nat) := by rw [Rat.natCast_mul,Rat.natCast_ofNat,e]
  have d := O.divides z w (m:=1) (by simp)
  rw [Nat.pow_one] at d
  exact Junction.nondiv l g ((Junction.cop hp (Junction.nondiv (by decide : 0<6) (by omega))).dvd_of_dvd_mul_left d)

end Trident
