import Plus.More67Square
namespace More67
open Poly Narrow Count15
set_option maxHeartbeats 1600000
variable {a b i j u v s t q : Nat}

structure Quad (a b i j u v s t : Nat) : Prop where
  i₀ : 1≤i
  j₀ : 1≤j
  i₂ : i≤2
  j₂ : j≤2
  up : 0<u
  vp : 0<v
  tp : 0<t
  cop : u.Coprime v
  sum : s=u+v
  gap : t+j*u=i*v
  eq : 24*a^2*u*v=prime*b^2*s*t

theorem boxBase (pa : 0<a) (pb : 0<b) (il : 1≤i) (ih : i≤2) (jl : 1≤j) (jh : j≤2)
    (root : Root (Beq (24*(a:Int)^2) (prime*(b:Int)^2) i j)) :
    ∃u v s t,Quad a b i j u v s t := by
  obtain ⟨x,y,h,g,e⟩ := root
  obtain ⟨r,l,d,f,z,dp,c⟩ := Gate66.primitive h (show 0<y-x by omega)
  have r0 : 0<r := Int.lt_of_mul_lt_mul_left (show d*0<d*r by rw [Int.mul_zero,←f];omega) (by omega)
  have l0 : 0<l := Int.lt_of_mul_lt_mul_left (show d*0<d*l by rw [Int.mul_zero,←z];omega) (by omega)
  let m := (i:Int)*l-j*r
  have eq : 24*(a:Int)^2*r*l=prime*(b:Int)^2*(r+l)*m := by
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (show 0<d^2 from Int.pow_pos dp))
    have w : y=d*r+d*l := by omega
    unfold Beq at e
    rw [w,f] at e
    unfold m
    grind
  have t0 : 0<m := by
    have e₁ : 0<24*(a:Int)^2*r*l := Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide)
      (Int.pow_pos (by omega))) r0) l0
    rw [eq] at e₁
    have hp : 0<(prime:Int)*(b:Int)^2*(r+l) :=
      Int.mul_pos (Int.mul_pos (by decide) (Int.pow_pos (by omega))) (by omega)
    exact Int.lt_of_mul_lt_mul_left (by rw [Int.mul_zero];exact e₁) (Int.le_of_lt hp)
  refine ⟨r.natAbs,l.natAbs,r.natAbs+l.natAbs,m.natAbs,il,jl,ih,jh,by omega,by omega,
    by omega,c.symm,rfl,?_,?_⟩
  · apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,Int.natAbs_of_nonneg (Int.le_of_lt r0),
      Int.natAbs_of_nonneg (Int.le_of_lt l0),Int.natAbs_of_nonneg (Int.le_of_lt t0)]
    unfold m;omega
  · apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,
      Int.natAbs_of_nonneg (Int.le_of_lt r0),Int.natAbs_of_nonneg (Int.le_of_lt l0),
      Int.natAbs_of_nonneg (Int.le_of_lt t0)]
    exact eq

theorem factorSmall (p : IsPrime q) (l : 0<i) (m : i≤4) (e : q∣i) : q∣6 := by
  have z := Nat.le_of_dvd l e
  have b := p.1
  have w : q≠4 := by intro h;rw [h] at p;exact p.2 2 (by decide) (by decide) rfl
  rcases (show q=2 ∨ q=3 by omega) with rfl|rfl <;> decide

variable (Q : Quad a b i j u v s t)
include Q

theorem Quad.disjoint (p : IsPrime q) (n : ¬q∣6) :
    (q∣u → ¬q∣v) ∧ (q∣u*v → ¬q∣s*t) ∧ (q∣s → ¬q∣t) := by
  have x := Q.i₀;have y := Q.j₀;have z := Q.i₂;have w := Q.j₂
  have cv (e : q∣u) (f : q∣v) : False := by
    have d := Nat.dvd_gcd e f
    rw [Q.cop.gcd_eq_one] at d
    exact (Nat.ne_of_gt p.1) (Nat.eq_one_of_dvd_one d)
  have cs (e : q∣u*v) (f : q∣s) : False := by
    rw [Q.sum] at f
    rcases splitPrime p e with g|g
    · exact cv g ((Nat.dvd_add_iff_right g).mpr f)
    exact cv ((Nat.dvd_add_iff_left g).mpr f) g
  refine ⟨cv,?_,?_⟩
  · intro e f
    rcases splitPrime p f with g|g
    · exact cs e g
    rcases splitPrime p e with r|r
    · have d : q∣i*v := by rw [←Q.gap];exact Nat.dvd_add g (Nat.dvd_mul_left_of_dvd r _)
      exact cv r ((Junction.cop p (fun r => n (factorSmall p x (by omega) r))).dvd_of_dvd_mul_left d)
    have d : q∣j*u := (Nat.dvd_add_iff_right g).mpr (by rw [Q.gap];exact Nat.dvd_mul_left_of_dvd r _)
    exact cv ((Junction.cop p (fun r => n (factorSmall p y (by omega) r))).dvd_of_dvd_mul_left d) r
  · intro e f
    have d : q∣(i+j)*v := by
      rw [show (i+j)*v=t+j*s by rw [Q.sum];have := Q.gap;grind]
      exact Nat.dvd_add f (Nat.dvd_mul_left_of_dvd e _)
    have dv := (Junction.cop p (fun r => n (factorSmall (i:=i+j) p (by omega) (by omega) r))).dvd_of_dvd_mul_left d
    exact cs (Nat.dvd_mul_left_of_dvd dv _) e

theorem Quad.squared (pb : 0<b) : Sq (u*v*s*t*(6*prime)) := by
  apply strip pb
  refine ⟨12*a*u*v,?_⟩
  calc
    _ = (prime*b^2*s*t)*(6*u*v) := by ac_rfl
    _ = _ := by rw [←Q.eq];grind

theorem Quad.unitST (unit : ¬prime∣a) : ¬prime∣s*t := by
  have n : ¬prime∣6 := by decide
  have d : prime∣u*v := by
    have r : prime ∣ 24*a^2*(u*v) := by
      rw [←Nat.mul_assoc,Q.eq, Nat.mul_assoc prime, Nat.mul_assoc prime]
      exact Nat.dvd_mul_right _ _
    exact ((Junction.cop prime_ok (show ¬prime∣24 by decide)).mul_right
      ((Junction.cop prime_ok unit).pow_right 2)).dvd_of_dvd_mul_left r
  exact (Q.disjoint prime_ok n).2.1 d
end More67
