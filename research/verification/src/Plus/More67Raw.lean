import Plus.More67Width
namespace More67.Scale
open Poly Narrow
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {a b k m i j x y R A B L H M D s t : Nat}

/-- The leading term after homogenization forces an integral root.
First cancel a common factor, then use coprimality on the remaining equation. -/
theorem cubic (p : 0<R) (e : A+B=L*R) (d : ∀g,g∣A → g∣B → g*R^2∣A^2*B) : R∣A ∧ R∣B := by
  let g := Nat.gcd A R
  have l : 0<g := Nat.gcd_pos_of_pos_right _ p
  obtain ⟨a,r,c,f,h⟩ := Nat.exists_coprime A R
  change A=a*g at f
  change R=r*g at h
  have e1 : g∣A := Nat.gcd_dvd_left _ _
  have e2 : g∣R := Nat.gcd_dvd_right _ _
  have e3 : g∣B := (Nat.dvd_add_iff_right e1).mpr (by rw [e];exact Nat.dvd_mul_left_of_dvd e2 L)
  obtain ⟨b,i⟩ := e3
  have v : a+b=L*r := by
    apply Nat.eq_of_mul_eq_mul_right l
    rw [Nat.add_mul,←f,Nat.mul_comm b,←i,e,Nat.mul_assoc,←h]
  have z : r^2∣a^2*b := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos l (n:=3))
    have z := d g e1 ⟨b,i⟩
    rw [f,h,i] at z
    rw [show g^3*r^2=g*(r*g)^2 by grind,show g^3*(a^2*b)=(a*g)^2*(g*b) by grind]
    exact z
  have q := (c.symm.pow_left 2 |>.pow_right 2).dvd_of_dvd_mul_left z
  have b' : r∣b := Nat.dvd_trans (by rw [Nat.pow_two];exact Nat.dvd_mul_right _ _) q
  have one := c.symm.eq_one_of_dvd ((Nat.dvd_add_iff_left b').mpr (by rw [v];exact Nat.dvd_mul_left _ _))
  rw [one,Nat.one_mul] at h
  rw [h];exact ⟨e1,⟨b,i⟩⟩

theorem scaledRoot (p : 0<R) (e : A+B=48*a*R)
    (q : A^2*B+96*i*prime*R^2*b^2*A=96*j*prime*R^2*b^2*B)
    (nb : ¬prime∣b) (jp : 0<j) (jc : j<prime) :
    R*prime∣B := by
  have d (g) (l : g∣A) (u : g∣B) : g*R^2∣A^2*B := by
    apply (Nat.dvd_add_iff_left (show g*R^2∣96*i*prime*R^2*b^2*A by
      obtain ⟨f,h⟩ := l
      rw [h];exact ⟨96*i*prime*b^2*f,by ac_rfl⟩)).mpr
    rw [q]
    obtain ⟨f,h⟩ := u
    rw [h];exact ⟨96*j*prime*b^2*f,by ac_rfl⟩
  obtain ⟨⟨s,f⟩,⟨t,h⟩⟩ := cubic p e d
  have z : s^2*t+96*i*prime*b^2*s=96*j*prime*b^2*t := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos p (n:=3))
    rw [f,h] at q
    rw [Nat.mul_add,show R^3*(s^2*t)=(R*s)^2*(R*t) by grind,
      show R^3*(96*i*prime*b^2*s)=96*i*prime*R^2*b^2*(R*s) by grind,q]
    grind
  have dl : prime∣96*i*prime*b^2*s := ⟨96*i*b^2*s,by ac_rfl⟩
  have dr : prime∣96*j*prime*b^2*t := ⟨96*j*b^2*t,by ac_rfl⟩
  have ds := (Nat.dvd_add_iff_left dl).mpr (z.symm ▸ dr : prime∣s^2*t+96*i*prime*b^2*s)
  have dt : prime∣t := by
    rcases splitPrime prime_ok ds with l|l
    · rw [Nat.pow_two] at l
      have u := (splitPrime prime_ok l).elim id id
      have zz : prime^2∣96*j*prime*b^2*t := by
        rw [←z,Nat.pow_two,Nat.pow_two]
        exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul u u) _)
          (Nat.mul_dvd_mul (show prime∣96*i*prime*b^2 from ⟨96*i*b^2,by ac_rfl⟩) u)
      rw [Nat.pow_two,show 96*j*prime*b^2*t=prime*(96*j*b^2*t) by ac_rfl] at zz
      have m := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<prime) zz
      exact (((Junction.cop prime_ok (by decide : ¬prime∣96)).mul_right
        (Junction.cop prime_ok (smaller jp jc))).mul_right
        ((Junction.cop prime_ok nb).pow_right 2)).dvd_of_dvd_mul_left m
    exact l
  rw [h];exact Nat.mul_dvd_mul (Nat.dvd_refl _) dt

theorem Width.units (p : Width k m R x a b) : ¬prime∣a ∧ ¬prime∣b := by
  have z (h : prime∣a*b) := Nat.ne_of_gt prime_ok.1 (p.unit.symm.eq_one_of_dvd h)
  exact ⟨fun f => z (Nat.dvd_mul_right_of_dvd f _),fun f => z (Nat.dvd_mul_left_of_dvd f _)⟩

theorem extract (p : ¬prime∣b) (h : R*prime∣b*y) :
    ∃C, y=prime*C ∧ R∣b*C := by
  have a := Nat.dvd_trans (Nat.dvd_mul_left prime R) h
  obtain ⟨C,r⟩ := (Junction.cop prime_ok p).dvd_of_dvd_mul_left a
  refine ⟨C,r,?_⟩
  rw [Nat.mul_comm R,r,show b*(prime*C)=prime*(b*C) by ac_rfl] at h
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<prime) h

theorem Width.measure (p : Width k m R x a b) (e : x*y=48*m*prime*R^2) :
    ∃B, y=prime*B ∧ R∣a*B := by
  apply extract p.units.1
  rw [p.area e,Nat.mul_comm prime];exact Nat.dvd_mul_right _ _

/-- Equations for the two designated children of an actual integral full Y.
The horizontal distances from the apex to opposite sides are s and D. -/
structure Junction (k R x D s t i j : Nat) : Prop where
  sp : 0<s
  dp : 0<D
  sum : s+D=x
  first : D*t=48*i*prime*R^2
  second : s*(2*t+s)=96*j*prime*R^2
  weights : 0<i ∧ 0<j ∧ i+j≤k

theorem Junction.identity (w : Junction k R x D s t i j) :
    s^2*D+96*i*prime*R^2*s=96*j*prime*R^2*D := by
  rw [←w.second,show 96*i*prime*R^2=2*(D*t) by rw [w.first];grind]
  grind

theorem Junction.distance (w : Junction k R x D s t i j) (p : Width k m R x a b)
    (l : k≤1692338) : ∃C, D=prime*C ∧ R∣b*C := by
  have u := w.weights
  apply extract p.units.2
  apply scaledRoot (A:=b*s) (a:=a) (i:=i) (j:=j) p.rp _ _ p.units.2 u.2.1
    (by unfold prime;omega)
  · rw [←Nat.mul_add,w.sum,p.eq]
  calc
    _ = b^3*(s^2*D+96*i*prime*R^2*s) := by grind
    _ = _ := by rw [w.identity];grind
end More67.Scale
