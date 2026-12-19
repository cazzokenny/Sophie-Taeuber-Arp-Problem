import Plus.Step68Weighted
namespace Exchange68
set_option maxHeartbeats 1800000
variable {A B C K L m n j i f M : Nat}

theorem oneValue (squares : f^5≤L^5*n^3*j^2) (intervals : j^3*i≤C*n^2*B^6) :
    f^15*i^2≤L^15*C^2*n^13*B^12 := by
  have h := Nat.mul_le_mul_right (i^2) (Nat.pow_le_pow_left squares 3)
  simp only [Nat.mul_pow,←Nat.pow_mul] at h
  have k := Nat.mul_le_mul_left (L^15*n^9) (Nat.pow_le_pow_left intervals 2)
  simp only [Nat.mul_pow,←Nat.pow_mul] at k
  change L^15*n^9*(j^6*i^2)≤L^15*n^9*(C^2*n^4*B^12) at k
  rw [show n^13=n^9*n^4 from Nat.pow_add _ 9 4]
  apply Nat.le_trans h
  apply Nat.le_trans _ (Nat.le_trans k (Nat.le_of_eq (by ac_rfl)))
  exact Nat.le_of_eq (by ac_rfl)

theorem aggregate {count J : Nat → Nat}
    (size : M≤A*B^5) (marks : m≤K*total count M)
    (sq : ∀ i, 0<i → i≤M → count i^5≤L^5*n^3*J i^2)
    (pieces : ∀ i, 0<i → i≤M → J i^3*i≤C*n^2*B^6) :
    m^15≤(2*K)^15*L^15*C^2*A^13*n^13*B^77 := by
  have z := weighted (n:=M) (f:=count)
    fun i p q => oneValue (sq i p q) (pieces i p q)
  have h := Nat.pow_le_pow_left marks 15
  rw [Nat.mul_pow] at h
  have t := Nat.le_trans h (Nat.mul_le_mul_left _ z)
  have k := Nat.mul_le_mul_left (K^15)
    (Nat.mul_le_mul_left (2^15*(L^15*C^2*n^13*B^12)) (Nat.pow_le_pow_left size 13))
  apply Nat.le_trans (Nat.le_trans t k)
  rw [Nat.mul_pow A,←Nat.pow_mul,Nat.mul_pow 2,show B^77=B^12*B^65 from Nat.pow_add _ 12 65]
  exact Nat.le_of_eq (by ac_rfl)

theorem exponent (budget : B*m≤2*n) (sum : m^15≤K*n^13*B^77) :
    m^92≤K*2^77*n^90 := by
  have h := Nat.mul_le_mul_right (m^77) sum
  have z := Nat.pow_le_pow_left budget 77
  rw [Nat.mul_pow,Nat.mul_pow] at z
  rw [←Nat.pow_add, Nat.mul_assoc] at h
  apply Nat.le_trans (Nat.le_trans h (Nat.mul_le_mul_left _ z))
  rw [show n^90=n^13*n^77 from Nat.pow_add _ 13 77]
  exact Nat.le_of_eq (by ac_rfl)

/-- Integer-power form. L bounds the slowly varying factor in the square estimate. -/
theorem pathBound {count J : Nat → Nat} (budget : B*m≤2*n)
    (size : M≤A*B^5) (marks : m≤K*total count M)
    (sq : ∀ i, 0<i → i≤M → count i^5≤L^5*n^3*J i^2)
    (pieces : ∀ i, 0<i → i≤M → J i^3*i≤C*n^2*B^6) :
    m^92≤(2*K)^15*L^15*C^2*A^13*2^77*n^90 :=
  exponent budget (aggregate size marks sq pieces)
end Exchange68
