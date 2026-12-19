import Plus.Reach
open Poly
namespace Contact
set_option maxHeartbeats 1600000
def Pole (p : Nat) (x : Rat) := ¬O p x ∧ O p (p*x)

variable {p : Nat} {x y : Rat}

theorem poleShift (e : O p (x-y)) (h : Pole p x) : Pole p y := by
  refine ⟨fun w => h.1 ((O.shift e).mp w),?_⟩
  exact (h.2.sub ((O.natural p p).mul e)).change (by grind)

theorem poleHalf (hp : IsPrime p) (gt : 3<p) (h : Pole p (2*x)) : Pole p x := by
  have k : p.Coprime 2 := Junction.cop hp (Junction.nondiv (by decide) (by omega))
  have b : O p ((2:Rat)⁻¹) := ⟨2,by decide,k,1,by
    simp only [Rat.natCast_ofNat,Rat.intCast_ofNat];exact Rat.inv_mul_cancel 2 (by grind)⟩
  refine ⟨fun w => h.1 ((w.add w).change (by grind)),?_⟩
  have v := Rat.inv_mul_cancel 2 (show (2:Rat)≠0 by grind)
  exact (b.mul h.2).change (by grind)

theorem noSquaredPole (hp : IsPrime p) (u : ¬O p x) (h : O p (p*x^2)) : False := by
  have w : p∣x.den := by
    by_cases a : p∣x.den
    · exact a
    exact False.elim (u ⟨x.den,x.den_pos,Junction.cop hp a,_,O.reduced x⟩)
  obtain ⟨b,_,r,k,t⟩ := h
  have p0 : (p:Int)≠0 := by have := hp.1;omega
  obtain ⟨d,e⟩ := w
  have v : (p:Int) ∣ (x.num)^2*b := by
    refine ⟨k*d^2,?_⟩
    apply Int.eq_of_mul_eq_mul_left p0
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_pow,Rat.intCast_mul,Rat.intCast_natCast,←O.reduced,←t]
    rw [e,Rat.natCast_mul];grind
  have g := Int.natAbs_dvd_natAbs.mpr v
  simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at g
  have z := r.dvd_of_dvd_mul_right g
  have j := (x.reduced.pow_left 2).symm
  have l := Nat.dvd_gcd (show p∣x.den from ⟨_,e⟩) z
  rw [j] at l
  have := Nat.le_of_dvd (by decide : 0<1) l;have := hp.1;omega

theorem mixed (hp : IsPrime p) (u : ¬O p x) (a : O p y)
    (e : O p (p*(x^2+x*y))) : False := by
  have z : O p (p*x) := O.cancel hp (x:=x+y) (fun w => u ((w.sub a).change (by grind)))
    (e.change (by grind))
  exact noSquaredPole hp u ((e.sub (z.mul a)).change (by grind))

theorem vertical {a b : Point} (hp : IsPrime p) (gt : 3<p) (ab : a.x=b.x) (c : ¬O p a.x)
    (l : O p a.y ∨ O p a.z) (r : O p b.y ∨ O p b.z) (e : Pole p (cost p a b)) :
    ((O p a.y ∧ O p b.y) ∨ (O p a.z ∧ O p b.z)) ∧ Pole p (a.x*(b.y-a.y)) := by
  have bc : ¬O p b.x := by rwa [←ab]
  rcases l with l|l <;> rcases r with r|r
  · refine ⟨.inl ⟨l,r⟩,poleHalf hp gt (poleShift ?_ e)⟩
    exact ((Fy l).sub (Fy r)).change (by unfold cost det;rw [←ab];grind)
  · exfalso
    have z := (Fy l).sub (Fz r)
    have v : O p (cost p a b+(a.x^2+a.x*((a.y-b.z)+(a.y-b.z)))) := by
      apply (z.sub r.sq).change
      unfold cost det Point.z;rw [←ab];grind
    exact mixed hp c ((l.sub r).add (l.sub r))
      ((((O.natural p p).mul v).sub e.2).change (by grind))
  · exfalso
    have z := (Fz l).sub (Fy r)
    have v : O p (cost p a b-(a.x^2+a.x*((b.y-a.z)+(b.y-a.z)))) := by
      apply (z.add l.sq).change
      unfold cost det Point.z;rw [←ab];grind
    exact mixed hp c ((r.sub l).add (r.sub l))
      ((e.2.sub ((O.natural p p).mul v)).change (by grind))
  · refine ⟨.inr ⟨l,r⟩,poleHalf hp gt (poleShift ?_ e)⟩
    apply (((Fz l).sub (Fz r)).add (l.sq.sub r.sq)).change
    unfold cost det Point.z;rw [←ab];grind
#print axioms vertical
end Contact
