import Plus.More67Scale
namespace More67.Scale
open Poly Narrow
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
variable {A R H E F U i j m B C W r z k S : Nat} {d : Row}

/-- Clearing the denominator in a monic quadratic, without valuations. -/
theorem monic (l : 0<R) (t : R^2∣A*(A+H*R)) : R∣A := by
  obtain ⟨x,y,c,a,b⟩ := Nat.exists_coprime A R
  let g := Nat.gcd A R
  have p : 0<g := Nat.gcd_pos_of_pos_right _ l
  have w : y^2 ∣ x*(x+H*y) := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos p (n:=2))
    rw [←Nat.mul_pow,show g*y=R by rw [Nat.mul_comm];exact b.symm]
    rw [show g^2*(x*(x+H*y))=x*g*(x*g+H*(y*g)) by grind,←a,←b]
    exact t
  have u := Nat.dvd_trans (show y∣y^2 by rw [Nat.pow_two];exact Nat.dvd_mul_right _ _) w
  have h := c.symm.dvd_of_dvd_mul_left u
  have f := c.symm.eq_one_of_dvd ((Nat.dvd_add_iff_left (Nat.dvd_mul_left y H)).mpr h)
  rw [f,Nat.one_mul] at b
  exact b.symm ▸ Nat.gcd_dvd_left A R

theorem multiple24 (h : 96∣z^2) : 24∣z := by
  have t : ∀n∈List.range 96,n^2%96=0 → n%24=0 := by decide +kernel
  have d := t (z%96) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) (by
    rw [Nat.pow_two,←Nat.mul_mod,←Nat.pow_two];exact Nat.mod_eq_zero_of_dvd h)
  rw [Nat.mod_mod_of_dvd _ (by decide : 24∣96)] at d
  exact Nat.dvd_of_mod_eq_zero d

theorem integral (l : 0<R)
    (e : A*(A+96*i*E*R)=96*j*prime*R^2*z^2) :
    ∃r, A=24*r*R ∧ 6*r*(r+4*i*E)=j*prime*z^2 := by
  have v := monic (A:=A) (H:=96*i*E) l (by
    rw [e];exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _)
  obtain ⟨u,hu⟩ := v
  have a : u*(u+96*i*E)=96*j*prime*z^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos l (n:=2))
    rw [show R^2*(u*(u+96*i*E))=R*u*(R*u+96*i*E*R) by grind,←hu,e]
    ac_rfl
  have dv : 96∣u^2 := by
    rw [Nat.pow_two]
    apply (Nat.dvd_add_iff_left (show 96∣u*(96*i*E) from
      Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ i) E) u)).mpr
    rw [←Nat.mul_add,a]
    exact ⟨j*prime*z^2,by ac_rfl⟩
  obtain ⟨r,h⟩ := multiple24 dv
  refine ⟨r,by rw [hu,h,Nat.mul_comm],?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0<96 by decide)
  rw [show 96*(6*r*(r+4*i*E))=24*r*(24*r+96*i*E) by grind,←h,a]
  ac_rfl

theorem bigE (w : 0<r) (b : r<2*k*z) (small : prime*z<48*k*E)
    (cap : k≤1692338) (t : i≤k) (e : 6*r*(r+4*i*E)=j*prime*z^2) :
    17725437≤E := by
  have dv : prime∣6*r*(r+4*i*E) := by
    rw [e];exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _
  have f := (Junction.cop prime_ok (by decide : ¬prime∣6)).dvd_of_dvd_mul_left
    (show prime∣6*(r*(r+4*i*E)) by rw [←Nat.mul_assoc];exact dv)
  have l : prime≤r+4*i*E := by
    rcases splitPrime prime_ok f with y|y
    · have := Nat.le_of_dvd w y;omega
    exact Nat.le_of_dvd (by omega) y
  have h1 := Nat.mul_le_mul_right z (Nat.mul_le_mul_left 2 cap)
  have h2 := Nat.mul_le_mul_right E (Nat.mul_le_mul_left 48 cap)
  have h3 := Nat.mul_le_mul_right E (Nat.mul_le_mul_left 4 (Nat.le_trans t cap))
  unfold prime at *
  omega

/-- The normalized equations of Study 15, Section 4, cleared of fractions.
Here W is B times the scaled length V, so no assumption that V is integral is needed. -/
structure Y (k U B C i j m W : Nat) : Prop where
  up : 0<U
  bp : 0<B
  cp : 0<C
  wp : 0<W
  size : B≤U
  unit : U.Coprime prime
  prim : U.Coprime (Nat.gcd B C)
  weight : i≤k
  total : W+prime*C*B=48*m*U^2
  width : W+prime*C*B≤48*k*U*B
  eq : W*C*(W*C+96*i*U^2*B)=96*j*prime*U^2*C^2*B^2

variable (v : Y k U B C i j m W)
include v

theorem Y.divide (hu : U=E*F) (hc : C=z*F) (fp : 0<F) (cap : k≤1692338) :
    17725437≤E ∧ ∃r, E^2∣B*(prime*z^2+24*E*r) := by
  let R := U*F*B
  have rp : 0<R := Nat.mul_pos (Nat.mul_pos v.up fp) v.bp
  have w : W*C*(W*C+96*i*E*R)=96*j*prime*R^2*z^2 := by
    have h := v.eq
    unfold R
    rw [show 96*i*E*(U*F*B)=96*i*U^2*B by rw [hu];grind,h,hc]
    grind
  obtain ⟨r,a,b⟩ := integral rp w
  have pos : 0<r := by
    have l := Nat.mul_pos v.wp v.cp
    rw [a] at l
    cases r with
    | zero => simp at l
    | succ _ => exact Nat.zero_lt_succ _
  have bound : prime*C*B<48*k*U*B := Nat.lt_of_lt_of_le
    (Nat.lt_add_of_pos_left v.wp) v.width
  have sm := Nat.lt_of_mul_lt_mul_right bound
  have ww : W<48*k*U*B := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<prime) v.cp) v.bp)) v.width
  have small : prime*z<48*k*E := by
    apply Nat.lt_of_mul_lt_mul_right (a:=F)
    rw [Nat.mul_assoc,←hc,Nat.mul_assoc (48*k),←hu]
    exact sm
  have bnd : r<2*k*z := by
    apply Nat.lt_of_mul_lt_mul_left (a:=24*R)
    rw [show 24*R*r=W*C by rw [a];ac_rfl,show 24*R*(2*k*z)=48*k*U*B*C by
      unfold R;rw [hc];grind]
    exact Nat.mul_lt_mul_of_pos_right ww v.cp
  refine ⟨bigE pos bnd small cap v.weight b,?_⟩
  refine ⟨r,?_⟩
  have e : B*(prime*z^2+24*E*r)=48*m*E^2*C := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos fp (n:=2))
    calc
      _ = W*C+prime*C*B*C := by
        rw [a];unfold R;rw [hu,hc];grind
      _ = (W+prime*C*B)*C := by rw [Nat.add_mul]
      _ = _ := by rw [v.total,hu];grind
  rw [e];exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _

theorem Y.split (cap : k≤1692338) :
    ∃E F, U=E*F ∧ 17725437≤E ∧ E≤F ∧ E.Coprime F ∧ E^2∣B ∧ F∣C := by
  obtain ⟨E,z,c,hu,hc⟩ := Nat.exists_coprime U C
  let F := Nat.gcd U C
  have fp : 0<F := Nat.gcd_pos_of_pos_right _ v.cp
  obtain ⟨e,r,h⟩ := v.divide hu hc fp cap
  have ep : 0<E := by omega
  have u : E∣U := ⟨F,hu⟩
  have p : E.Coprime prime := by
    have t := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left E prime) u) (Nat.gcd_dvd_right E prime)
    rw [v.unit.gcd_eq_one] at t
    exact Nat.eq_one_of_dvd_one t
  have unit : E.Coprime (prime*z^2+24*E*r) := by
    let g := E.gcd (prime*z^2+24*E*r)
    have g1 : g∣E := Nat.gcd_dvd_left _ _
    have g2 : g∣prime*z^2+24*E*r := Nat.gcd_dvd_right _ _
    have g3 := (Nat.dvd_add_iff_left
      (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd g1 24) r)).mpr g2
    have g4 := Nat.dvd_gcd g1 g3
    rw [(p.mul_right (c.pow_right 2)).gcd_eq_one] at g4
    exact Nat.eq_one_of_dvd_one g4
  have sq := (unit.pow_left 2).dvd_of_dvd_mul_right h
  have eb := Nat.dvd_trans (Nat.dvd_mul_right E E) (by rw [Nat.pow_two] at sq;exact sq : E*E∣B)
  have w : E≤F := by
    have a := Nat.le_trans (Nat.le_of_dvd v.bp sq) v.size
    rw [hu,Nat.pow_two] at a
    exact Nat.le_of_mul_le_mul_left a ep
  have cop : E.Coprime F := by
    have a := Nat.dvd_trans (Nat.gcd_dvd_left E F) eb
    have b := Nat.dvd_trans (Nat.gcd_dvd_right E F) (Nat.gcd_dvd_right U C)
    have t := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left E F) u) (Nat.dvd_gcd a b)
    rw [v.prim.gcd_eq_one] at t
    exact Nat.eq_one_of_dvd_one t
  exact ⟨E,F,hu,e,w,cop,sq,Nat.gcd_dvd_right U C⟩

theorem Y.large (cap : k≤1692338) :
    314191116840969≤U ∧ Spread U := by
  obtain ⟨E,F,h,e,a,c,_,_⟩ := v.split cap
  have f := Nat.le_trans e a
  rw [h]
  refine ⟨Nat.mul_le_mul e f,?_⟩
  intro q p
  by_cases g : q∣E
  · refine ⟨F,Nat.dvd_mul_left _ _,by have := Nat.pow_le_pow_left f 2;omega,?_⟩
    intro b
    have u := Nat.dvd_gcd g b
    rw [c.gcd_eq_one] at u
    have := Nat.eq_one_of_dvd_one u
    have := p.1;omega
  exact ⟨E,Nat.dvd_mul_right _ _,by have := Nat.pow_le_pow_left e 2;omega,g⟩

omit v in
theorem firstY (h : d∈rows) (s : 0<S) (div : U∣budget d.k.toNat S)
    (y : Y d.k.toNat U B C i j m W) :
    185655063≤S ∧ Restriction d.k.toNat S := by
  have cap := (rowLimits h).2
  obtain ⟨u,g⟩ := y.large cap
  have t := Nat.le_of_dvd s (Nat.gcd_dvd_left S (fac (d.k.toNat-1)))
  have p : 0<budget d.k.toNat S := Nat.mul_pos (rowLimits h).1 (Nat.gcd_pos_of_pos_right _ (facPos _))
  have z := Nat.le_trans (Nat.le_of_dvd p div) (Nat.mul_le_mul cap t)
  exact ⟨by omega,conclude h s div (by omega) g⟩
end More67.Scale
