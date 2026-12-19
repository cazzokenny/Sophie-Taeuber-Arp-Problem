import Plus.More67Physical
namespace More67.Scale
open Poly Narrow
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {k m R x a b u v r s z i j L n Q D H J h : Nat}

/-- A base-parallel chord in a trapezoid away from the original chain.
The old bases are r and s, the new one is z. The two heights are u and v. -/
structure Section (m R x u v r s z i j : Nat) : Prop where
  up : 0<u
  vp : 0<v
  sp : 0<s
  cap : r≤prime*R
  height : u+v=x
  long : z+u=r
  short : s+v=z
  weights : 0<i ∧ 0<j ∧ i+j=m
  whole : x*(r+s)=96*m*prime*R^2
  upper : u*(r+z)=96*i*prime*R^2
  lower : v*(z+s)=96*j*prime*R^2

theorem Width.sumBase (p : Width k m R x a b) (e : x*L=96*m*prime*R^2) :
    a*L=prime*R*(2*m*b) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0<48) p.rp)
  calc
    _ = 48*a*R*L := by ac_rfl
    _ = b*(x*L) := by rw [←p.eq];ac_rfl
    _ = _ := by rw [e,Nat.pow_two];grind

theorem clearedEnd (t : s+x=r) (w : b*x=48*a*R)
    (e : a*(r+s)=prime*R*(2*m*b)) : R∣a*b*s := by
  have h : 2*(a*b*s)+2*R*(24*a^2)=2*R*(prime*m*b^2) := by
    calc
      _ = 2*(a*b*s)+a*(b*x) := by rw [w];grind
      _ = b*(a*(r+s)) := by rw [←t];grind
      _ = _ := by rw [e];grind
  rw [Nat.mul_assoc 2 R,Nat.mul_assoc 2 R,←Nat.mul_add] at h
  have l := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).mpr (by rw [l];exact Nat.dvd_mul_right _ _)

theorem clearedMiddle (e : s+v=z) (l : v*(z+s)=96*j*prime*R^2)
    (d : R∣L*s) : R∣L*z := by
  have q : (L*z)^2=(L*s)^2+L^2*(96*j*prime*R^2) := by rw [←l,←e];grind
  apply (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
  rw [q]
  exact Nat.dvd_add ((Nat.pow_dvd_pow_iff (by decide : 2≠0)).mpr d)
    (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left _ _) _)

theorem chooseEnd (rp : 0<R) (t : z+u=r) (e : s+v=z)
    (l : v*(z+s)=96*j*prime*R^2) (d : R∣L*s) (f : R*prime∣L*(r+s)) :
    R*prime∣L*v ∨ R*prime∣L*u := by
  have h := clearedMiddle e l d
  have g : R∣L*v := (Nat.dvd_add_iff_right d).mpr (by rw [←Nat.mul_add,e];exact h)
  obtain ⟨A,c⟩ := g
  obtain ⟨B,b⟩ := (show R∣L*(z+s) by rw [Nat.mul_add];exact Nat.dvd_add h d)
  have q : A*B=L^2*(96*j*prime) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos rp (n:=2))
    calc
      _ = R*A*(R*B) := by grind
      _ = L^2*(v*(z+s)) := by rw [←c,←b,Nat.pow_two];ac_rfl
      _ = _ := by rw [l];ac_rfl
  have p : prime∣A*B := by rw [q];exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left _ _) _
  rcases splitPrime prime_ok p with a|a
  · rw [c];exact .inl (Nat.mul_dvd_mul (Nat.dvd_refl _) a)
  have y : R*prime∣L*(z+s) := by rw [b];exact Nat.mul_dvd_mul (Nat.dvd_refl _) a
  exact .inr ((Nat.dvd_add_iff_right y).mpr (by
    rw [←Nat.mul_add,show z+s+u=r+s by omega];exact f))

structure Retained (m R x L D H J h : Nat) : Prop where
  distance : 0<D
  height : 0<H
  add : D+H=x
  weight : 1≤h ∧ h<m
  pos : 0<J
  limit : J≤2*(prime*R)
  gap : L=J+D ∨ J=L+D
  area : H*J=96*h*prime*R^2

theorem Section.pick (p : Width k m R x a b) (t : Section m R x u v r s z i j) :
    ∃D H J h, Retained m R x (r+s) D H J h ∧ R*prime∣a*b*D := by
  have A := p.sumBase t.whole
  have f : R*prime∣a*b*(r+s) := by
    rw [show a*b*(r+s)=b*(a*(r+s)) by ac_rfl,A,Nat.mul_comm prime R]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
  have l := t.long
  have w := t.short
  have i1 := t.up
  have i2 := t.vp
  have b1 := t.sp
  have b2 := t.cap
  have e := t.height
  have wh := t.weights
  have y := clearedEnd (show s+x=r by omega) p.eq A
  rcases chooseEnd p.rp l w t.lower y f with m|m
  · exact ⟨v,u,r+z,i,⟨i2,i1,by omega,by omega,by omega,by omega,.inr (by omega),t.upper⟩,m⟩
  exact ⟨u,v,z+s,j,⟨i1,i2,e,by omega,by omega,by omega,.inl (by omega),t.lower⟩,m⟩
end More67.Scale
