import Plus.More67Height
namespace More67.Scale
open Poly Narrow
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
variable {U a b c g h k u v w A B C x y : Nat}

/-- A normalized base cut after leaving the original trapezoid chain.
Equation (4) is written additively so there is no truncated difference. -/
structure Chord (k U a b c g h : Nat) : Prop where
  up : 0<U
  ap : 0<a
  bp : 0<b
  cp : 0<c
  al : a≤2*U
  bl : b≤2*U
  gap : a=b+c ∨ b=a+c
  small : prime*c<48*k*U
  unit : U.Coprime prime
  prim : U.Coprime (Nat.gcd a b)
  weights : 1≤h ∧ h<g ∧ g<k
  depth : 2*g*U≤k*a
  eq : 96*U^2*(g*b)=96*U^2*(h*a)+prime*(a*b*c)

theorem subcop (cop : x.Coprime y) (d : a∣x) (f : b∣y) : a.Coprime b := by
  have l := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left a b) d)
    (Nat.dvd_trans (Nat.gcd_dvd_right a b) f)
  rw [cop.gcd_eq_one] at l
  exact Nat.eq_one_of_dvd_one l

theorem leftUnit (p : U.Coprime (Nat.gcd a b)) : (Nat.gcd U a).Coprime b := by
  let r := Nat.gcd (Nat.gcd U a) b
  have l : r∣Nat.gcd U a := Nat.gcd_dvd_left _ _
  have t := Nat.dvd_gcd (Nat.dvd_trans l (Nat.gcd_dvd_left U a))
    (Nat.dvd_gcd (Nat.dvd_trans l (Nat.gcd_dvd_right U a)) (Nat.gcd_dvd_right _ b))
  rw [p.gcd_eq_one] at t
  exact Nat.eq_one_of_dvd_one t

theorem otherUnit (p : U.Coprime (Nat.gcd a b)) (l : a=b+c ∨ b=a+c) :
    U.Coprime (Nat.gcd a c) := by
  let r := Nat.gcd U (Nat.gcd a c)
  have g : r∣Nat.gcd a c := Nat.gcd_dvd_right _ _
  have i := Nat.dvd_trans g (Nat.gcd_dvd_left a c)
  have j := Nat.dvd_trans g (Nat.gcd_dvd_right a c)
  have y : r∣b := by
    rcases l with l|l
    · exact (Nat.dvd_add_iff_left j).mpr (l ▸ i)
    rw [l];exact Nat.dvd_add i j
  have t := Nat.dvd_gcd (Nat.gcd_dvd_left U (Nat.gcd a c)) (Nat.dvd_gcd i y)
  rw [p.gcd_eq_one] at t
  exact Nat.eq_one_of_dvd_one t

theorem alloc (e : U^2∣a*b*c) (p : U.Coprime (Nat.gcd a b))
    (d : U.Coprime (Nat.gcd a c)) : (Nat.gcd U a)^2∣a := by
  rw [Nat.mul_assoc] at e
  exact (((leftUnit p).mul_right (leftUnit d)).pow_left 2).dvd_of_dvd_mul_right
    (Nat.dvd_trans ((Nat.pow_dvd_pow_iff (by decide : 2≠0)).mpr (Nat.gcd_dvd_left U a)) e)

structure Parts (U a b c u v w : Nat) : Prop where
  total : U=u*v*w
  uv : u.Coprime v
  uw : u.Coprime w
  vw : v.Coprime w
  da : u^2∣a
  db : v^2∣b
  dc : w^2∣c

variable (p : Chord k U a b c g h)
include p
theorem Chord.square : U^2∣a*b*c := by
  apply (p.unit.pow_left 2).dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ 96) (h*a))).mpr
  rw [←p.eq]
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ 96) _

theorem Chord.parts :
    Parts U a b c (U.gcd a) (U.gcd b) (U.gcd c) := by
  have ab := p.prim
  have ba : U.Coprime (Nat.gcd b a) := by rw [Nat.gcd_comm b a];exact ab
  have ac := otherUnit ab p.gap
  have bc := otherUnit ba p.gap.symm
  have ca : U.Coprime (Nat.gcd c a) := by rw [Nat.gcd_comm c a];exact ac
  have cb : U.Coprime (Nat.gcd c b) := by rw [Nat.gcd_comm c b];exact bc
  have ij := subcop (leftUnit ab) (Nat.dvd_refl _) (Nat.gcd_dvd_right U b)
  have il := subcop (leftUnit ac) (Nat.dvd_refl _) (Nat.gcd_dvd_right U c)
  have jl := subcop (leftUnit bc) (Nat.dvd_refl _) (Nat.gcd_dvd_right U c)
  have t := p.square
  refine ⟨?_,ij,il,jl,alloc t ab ac,alloc (by rw [Nat.mul_comm b a];exact t) ba bc,
    alloc (by rw [show c*a*b=a*b*c by ac_rfl];exact t) ca cb⟩
  apply Nat.dvd_antisymm
  · have f := Nat.dvd_trans (show U∣U^2 by rw [Nat.pow_two];exact Nat.dvd_mul_right _ _) t
    have g := Nat.dvd_gcd (Nat.dvd_refl U) f
    exact Nat.dvd_trans (Nat.dvd_trans g (commonRight (a*b) c U))
      (Nat.mul_dvd_mul (commonRight a b U) (Nat.dvd_refl _))
  exact (il.mul_left jl).mul_dvd_of_dvd_of_dvd
    (ij.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    (Nat.gcd_dvd_left _ _)

theorem Chord.primeGap : prime < 2*k*U := by
  have d : h*a<g*b := by
    apply Nat.lt_of_mul_lt_mul_left (a:=96*U^2)
    rw [p.eq]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (by decide : 0<prime)
      (Nat.mul_pos (Nat.mul_pos p.ap p.bp) p.cp))
  have x : prime∣96*U^2*(g*b-h*a) := by
    obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt d)
    have y := p.eq
    rw [e,Nat.mul_add] at y
    rw [e,Nat.add_sub_cancel_left,Nat.add_left_cancel y]
    exact Nat.dvd_mul_right _ _
  have m := ((Junction.cop prime_ok (by decide : ¬prime∣96)).mul_right
    (p.unit.symm.pow_right 2)).dvd_of_dvd_mul_left x
  have l := Nat.le_of_dvd (by omega : 0<g*b-h*a) m
  have up := Nat.mul_le_mul_left g p.bl
  have v := Nat.mul_lt_mul_of_pos_right p.weights.2.2 (show 0<2*U by have := p.up;omega)
  rw [show 2*k*U=k*(2*U) by ac_rfl]
  omega

theorem Chord.lower (cap : k≤1692338) : 35450885≤U := by
  have y := p.primeGap
  have e := Nat.mul_le_mul_right U (Nat.mul_le_mul_left 2 cap)
  unfold prime at y
  omega

omit p in
theorem preserve (l : 6000000000000<U) (t : U=x*y) (b : x^2≤2*U) :
    3000000000000<y^2 := by
  have w : U*U≤U*(2*y^2) := by
    calc
      _ = x^2*y^2 := by rw [t,Nat.pow_two,Nat.pow_two];ac_rfl
      _ ≤ 2*U*y^2 := Nat.mul_le_mul_right _ b
      _ = _ := by ac_rfl
  have := Nat.le_of_mul_le_mul_left w (by omega)
  omega

theorem Chord.spread (big : 6000000000000<U) : Spread U := by
  generalize hu : U.gcd a=u
  generalize hv : U.gcd b=v
  generalize hw : U.gcd c=w
  have e := p.parts
  rw [hu,hv,hw] at e
  have a1 := Nat.le_trans (Nat.le_of_dvd p.ap e.da) p.al
  have b1 := Nat.le_trans (Nat.le_of_dvd p.bp e.db) p.bl
  have c1 := Nat.le_trans (Nat.le_of_dvd p.cp e.dc) (show c≤2*U by
    have := p.gap;have := p.al;have := p.bl;omega)
  intro q z
  by_cases i : q∣u
  · have l : U=u*(v*w) := by rw [e.total,Nat.mul_assoc]
    refine ⟨v*w,⟨u,by rw [l];ac_rfl⟩,preserve big l a1,fun f => ?_⟩
    have h := Nat.dvd_gcd i f
    rw [(e.uv.mul_right e.uw).gcd_eq_one] at h
    have := Nat.eq_one_of_dvd_one h;have := z.1;omega
  by_cases j : q∣v
  · have l : U=v*(u*w) := by rw [e.total];ac_rfl
    refine ⟨u*w,⟨v,by rw [l];ac_rfl⟩,preserve big l b1,fun f => ?_⟩
    have h := Nat.dvd_gcd j f
    rw [(e.uv.symm.mul_right e.vw).gcd_eq_one] at h
    have := Nat.eq_one_of_dvd_one h;have := z.1;omega
  have l : U=w*(u*v) := by rw [e.total];ac_rfl
  exact ⟨u*v,⟨w,e.total⟩,preserve big l c1,fun f => (splitPrime z f).elim i j⟩
end More67.Scale
