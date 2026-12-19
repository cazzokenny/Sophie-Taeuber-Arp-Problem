import Plus.More67First
namespace More67.Scale
open Poly Narrow
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {k m n a b x y R G U A B T : Nat}

/-- A branch, beginning in a peeled box. Only a shortening multiplies
the rational width parameter by retained weight over parent weight. -/
inductive Route (k : Nat) : Nat → Nat → Nat → Prop
  | box {m} (l : 0<m) (s : m<k) : Route k m k 1
  | keep {m n a b} (p : Route k m a b) (l : 0<n) (s : n<m) : Route k n a b
  | shorten {m n a b} (p : Route k m a b) (l : 0<n) (s : n<m) : Route k n (a*n) (b*m)

theorem Route.products (t : Route k m a b) :
    0<m ∧ m<k ∧ 0<a ∧ 0<b ∧ a≤k*b ∧
    a*fac (m-1)∣k*fac (k-1) ∧ b*fac m∣fac (k-1) := by
  induction t with
  | @box m l h =>
    refine ⟨l,h,by omega,by decide,by simp,?_,?_⟩
    · exact Nat.mul_dvd_mul (Nat.dvd_refl _) (facMono (by omega))
    rw [Nat.one_mul];exact facMono (by omega)
  | @keep m n a b t l s ih =>
    obtain ⟨_,h,u,v,i,c,d⟩ := ih
    exact ⟨l,by omega,u,v,i,
      Nat.dvd_trans (Nat.mul_dvd_mul (Nat.dvd_refl _) (facMono (show n-1≤m-1 by omega))) c,
      Nat.dvd_trans (Nat.mul_dvd_mul (Nat.dvd_refl _) (facMono (show n≤m by omega))) d⟩
  | @shorten m n a b t l s ih =>
    obtain ⟨j,h,u,v,i,c,d⟩ := ih
    have join (x r : Nat) (p : 0<r) : x*r*fac (r-1)=x*fac r := by
      cases r with
      | zero => omega
      | succ r => rw [Nat.succ_sub_one,fac];ac_rfl
    refine ⟨l,by omega,Nat.mul_pos u l,Nat.mul_pos v j,?_,?_,?_⟩
    · rw [←Nat.mul_assoc k];exact Nat.mul_le_mul i (by omega)
    · rw [join a n l]
      exact Nat.dvd_trans (Nat.mul_dvd_mul (Nat.dvd_refl _) (facMono (by omega))) c
    apply Nat.dvd_trans _ d
    rw [←join b m j];exact Nat.mul_dvd_mul (Nat.dvd_refl _) (facMono (by omega))

/-- Keep the two factorial bounds separate until cancellation. -/
structure Width (k m R x a b : Nat) : Prop where
  rp : 0<R
  weights : 0<m ∧ m<k
  ap : 0<a
  bp : 0<b
  eq : b*x=48*a*R
  limit : x≤48*k*R
  factors : a*b∣k*fac (k-1)
  unit : (a*b).Coprime prime

theorem unitBelow (cap : k≤1692338) (p : 0<k) :
    (k*fac (k-1)).Coprime prime := by
  apply Nat.Coprime.symm
  apply Junction.cop prime_ok
  intro h
  rcases splitPrime prime_ok h with u|u
  · exact smaller p (by unfold prime;omega) u
  have := facPrime prime_ok u;unfold prime at *;omega

theorem Route.width (t : Route k m a b) (p : 0<R) (e : b*x=48*a*R)
    (cap : k≤1692338) : ∃a b,Width k m R x a b := by
  obtain ⟨l,h,u,v,y,i,j⟩ := t.products
  obtain ⟨s,r,c,f,g⟩ := Nat.exists_coprime a b
  have gp := Nat.gcd_pos_of_pos_right a v
  have si : s∣a := ⟨_,f⟩
  have ri : r∣b := ⟨_,g⟩
  have dvd := c.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_trans (Nat.dvd_mul_right_of_dvd si _) i)
    (Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right_of_dvd ri _) j) k)
  refine ⟨s,r,p,⟨l,h⟩,Nat.pos_of_dvd_of_pos si u,Nat.pos_of_dvd_of_pos ri v,
    ?_,?_,dvd,subcop (unitBelow cap (by omega)) dvd (Nat.dvd_refl _)⟩
  · apply Nat.eq_of_mul_eq_mul_left gp
    rw [show a.gcd b*(r*x)=r*(a.gcd b)*x by ac_rfl,←g,e]
    rw [show a.gcd b*(48*s*R)=48*(s*a.gcd b)*R by ac_rfl,←f]
  apply Nat.le_of_mul_le_mul_left _ v
  rw [e,show b*(48*k*R)=48*(k*b)*R by ac_rfl]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ y)

theorem Width.area (w : Width k m R x a b) (e : x*y=48*m*prime*R^2) :
    a*y=prime*R*(m*b) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0<48) w.rp)
  calc
    _ = 48*a*R*y := by ac_rfl
    _ = b*(x*y) := by rw [←w.eq];ac_rfl
    _ = _ := by rw [e,Nat.pow_two];ac_rfl

theorem stripScalar (p : 0<T) (e : T*A∣T*B) : A∣B :=
  Nat.dvd_of_mul_dvd_mul_left p e

/-- G is a common scale. Its removal leaves a primitive triple. -/
theorem normalize (p : 0<R) (x y : Nat) :
    ∃G U A B, 0<G ∧ 0<U ∧ R=G*U ∧ x=G*A ∧ y=G*B ∧ U.Coprime (A.gcd B) := by
  let G := R.gcd (x.gcd y)
  have gp : 0<G := Nat.gcd_pos_of_pos_left _ p
  have d : G∣R := Nat.gcd_dvd_left _ _
  have e : G∣x.gcd y := Nat.gcd_dvd_right _ _
  obtain ⟨U,u⟩ := d
  obtain ⟨A,a⟩ := Nat.dvd_trans e (Nat.gcd_dvd_left _ _)
  obtain ⟨B,b⟩ := Nat.dvd_trans e (Nat.gcd_dvd_right _ _)
  refine ⟨G,U,A,B,gp,Nat.pos_of_dvd_of_pos (show U∣R from ⟨G,by rw [u,Nat.mul_comm]⟩) p,u,a,b,?_⟩
  apply Nat.eq_of_mul_eq_mul_left gp
  rw [Nat.mul_one,←Nat.gcd_mul_left,←Nat.gcd_mul_left,←u,←a,←b]

theorem consume (gp : 0<G) (h : R=G*U) (s : k*T=R)
    (i : x=G*A) (j : y=G*B) (c : U.Coprime (A.gcd B))
    (z : R∣a*b*x) (w : R∣a*b*y) (d : a*b∣k*fac (k-1)) :
    Common k T U ∧ U∣a*b := by
  have e1 : U∣a*b*A := by
    apply stripScalar gp
    rw [←h,show G*(a*b*A)=a*b*(G*A) by ac_rfl,←i];exact z
  have e2 : U∣a*b*B := by
    apply stripScalar gp
    rw [←h,show G*(a*b*B)=a*b*(G*B) by ac_rfl,←j];exact w
  have v := Nat.dvd_gcd e1 e2
  rw [Nat.gcd_mul_left] at v
  have l := c.dvd_of_dvd_mul_right v
  exact ⟨⟨⟨G,by rw [s,h,Nat.mul_comm]⟩,Nat.dvd_trans l d⟩,l⟩
end More67.Scale
