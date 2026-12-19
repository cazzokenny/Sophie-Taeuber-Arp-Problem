import Plus.More67Outer
namespace More67.Scale
open Poly Narrow
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {d : Row} {k S R m a b x q n U A B C u v w g h : Nat}

/-- A first counted cut on a branch after peeling a box. Widths and
areas are unnormalized integers. A trapezoid uses y for its mean base. -/
def Event (k S : Nat) : Prop :=
  ∃m a b x, Route k m a b ∧ b*x=48*a*(k*S) ∧
    ((∃y D s t i j, 0<y ∧ y≤prime*(k*S) ∧ x*y=48*m*prime*(k*S)^2 ∧
      Junction k (k*S) x D s t i j) ∨
     (∃u v r s z i j, Section m (k*S) x u v r s z i j))

theorem Event.first (cap : k≤1692338) (sp : 0<S) (e : Event k S) : First k S := by
  obtain ⟨m,a,b,x,route,f,h⟩ := e
  have rp := route.products
  obtain ⟨_,_,l⟩ := route.width (Nat.mul_pos (by omega : 0<k) sp) f cap
  rcases h with h|h
  · obtain ⟨y,D,s,t,i,j,yp,yl,yz,z⟩ := h
    obtain ⟨U,B,C,W,r,q⟩ := z.reduce l cap rfl yp yl yz
    exact ⟨U,r,.inl ⟨B,C,i,j,m,W,q⟩⟩
  obtain ⟨u,v,r,s,z,i,j,c⟩ := h
  obtain ⟨U,A,B,C,h,g,y⟩ := c.reduce l rfl
  exact ⟨U,g,.inr ⟨A,B,C,m,h,y⟩⟩

theorem alternative (r : d∈rows) (s : 0<S) (e : Event d.k.toNat S) :
    Restriction d.k.toNat S ∨ Residual :=
  reduction r s (e.first (rowLimits r).2 s)

theorem fromEvent (r : d∈rows) (s : 0<S) (e : Event d.k.toNat S) (finite : ¬Residual) :
    threshold ≤ side d.k.toNat S ∧ 6000000000000 < budget d.k.toNat S ∧
    Spread (budget d.k.toNat S) ∧ TwoPrimes d.k.toNat S ∧
    (∀q n, IsPrime q → ¬S∣q^n) :=
  scaleBound r s (e.first (rowLimits r).2 s) finite

theorem omitFactor (i : q∣u) (c : u.Coprime v)
    (t : v∣U) (s : U∣k*q^n) : v∣k := by
  have l := subcop c i (Nat.dvd_refl _)
  exact (l.symm.pow_right n).dvd_of_dvd_mul_right (Nat.dvd_trans t s)

theorem Search.noThird {c : Nat} (f : Search U a b c u v w A B C g h)
    (z : 0<k) (cap : k≤1692338) (s : U∣k*q^n) : ¬q∣w := by
  intro t
  have y := f.part
  have dv := omitFactor t (y.uw.symm.mul_right y.vw.symm) (show u*v∣U from ⟨_,y.total⟩) s
  have l := Nat.le_trans (Nat.le_of_dvd z dv) cap
  have h := f.third
  have e := f.range
  have b := f.positive.2.2
  have d1 := Nat.mul_le_mul_right w l
  have d2 : 1477120*w^2<U := by
    have := Nat.mul_le_mul_right (w^2) (Nat.mul_le_mul_left 1477120 b)
    omega
  have d3 := y.total
  have d4 : 1477120*w<1692338 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=w)
    rw [Nat.mul_assoc,←Nat.pow_two]
    omega
  have ww : w=1 := by omega
  rw [ww,Nat.mul_one] at d3;omega

theorem cutDivisor (p : IsPrime q) (t : U=u*v*w) (cop : u.Coprime v)
    (s : U∣k*q^n) (nw : ¬q∣w) :
    u*w∣k ∨ v*w∣k := by
  have free (y) (h : ¬q∣y) (f : y*w∣U) : y*w∣k :=
    (((Junction.cop p h).mul_right (Junction.cop p nw)).symm.pow_right n).dvd_of_dvd_mul_right
      (Nat.dvd_trans f s)
  by_cases h : q∣u
  · have nv : ¬q∣v := by
      intro g
      have z := Nat.dvd_gcd h g
      rw [cop.gcd_eq_one] at z
      exact (Nat.ne_of_gt p.1) (Nat.eq_one_of_dvd_one z)
    exact .inr (free _ nv ⟨u,by rw [t];ac_rfl⟩)
  exact .inl (free _ h ⟨v,by rw [t];ac_rfl⟩)

theorem largeDivisor {x y : Nat} (e : U=x*y) (g : x^2≤2*U)
    (p : 35450885≤U) : 4211≤y ∧ x≤2*y := by
  have xp := Nat.pos_of_dvd_of_pos (show x∣U from ⟨y,e⟩) (by omega : 0<U)
  have h : x≤2*y := by
    rw [e,Nat.pow_two,show 2*(x*y)=x*(2*y) by ac_rfl] at g
    exact Nat.le_of_mul_le_mul_left g xp
  refine ⟨?_,h⟩
  by_cases l : y≤4210
  · have a := Nat.mul_le_mul (by omega : x≤8420) l
    omega
  omega

/-- For a prime-power dilation, the surviving finite search must use
a large divisor of the actual row weight, in one of two prescribed ways. -/
theorem powerReduction (r : d∈rows) (p : IsPrime q) (e : Event d.k.toNat (q^n)) :
    q<d.k.toNat ∧
    ∃U a b c u v w A B C g h, Search U a b c u v w A B C g h ∧ ¬q∣w ∧
      ((u*w∣d.k.toNat ∧ 4211≤u*w ∧ v≤2*(u*w)) ∨
       (v*w∣d.k.toNat ∧ 4211≤v*w ∧ u≤2*(v*w))) := by
  have size := rowLimits r
  have sp : 0<q^n := Nat.pow_pos (by have := p.1;omega)
  obtain ⟨U,x,y|b⟩ := e.first size.2 sp
  · obtain ⟨_,_,_,_,_,_,w⟩ := y
    have h := (firstY r sp x.divides w).2.2.2.2
    exact False.elim (noPrimePower h p (Nat.dvd_refl _))
  obtain ⟨a,b,c,g,h,t⟩ := b
  have small : U≤6000000000000 := by
    by_cases l : 6000000000000<U
    · have z := (conclude r sp x.divides l (t.spread l)).2.2.2
      exact False.elim (noPrimePower z p (Nat.dvd_refl _))
    omega
  have below : q<d.k.toNat := by
    by_cases u : q∣fac (d.k.toNat-1)
    · have := facPrime p u;omega
    have l := ((Junction.cop p u).pow_left n).gcd_eq_one
    have d1 := x.divides
    unfold budget usable at d1
    rw [l,Nat.mul_one] at d1
    have := Nat.le_of_dvd size.1 d1
    have := t.lower size.2;omega
  obtain ⟨u,v,w,A,B,C,j⟩ := t.search size.2 small
  have nw := j.noThird size.1 size.2 x.scale
  refine ⟨below,U,a,b,c,u,v,w,A,B,C,g,h,j,nw,?_⟩
  rcases cutDivisor p j.part.total j.part.uv x.scale nw with z|z
  · exact .inl ⟨z,largeDivisor (show U=v*(u*w) by rw [j.part.total];ac_rfl)
      (Nat.le_trans (Nat.le_of_dvd t.bp j.part.db) t.bl) j.range.1⟩
  exact .inr ⟨z,largeDivisor (show U=u*(v*w) by rw [j.part.total];ac_rfl)
    (Nat.le_trans (Nat.le_of_dvd t.ap j.part.da) t.al) j.range.1⟩
end More67.Scale
