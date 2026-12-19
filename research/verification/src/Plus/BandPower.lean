import Plus.BandCounts
namespace Band
set_option maxHeartbeats 1500000
variable {p E F H m Q A d P c C : Nat}

/-- Here Q is an integer upper rounding of the real parameter. -/
theorem B.count (b : B p E F H m) (q : 0<Q) (l : m≤Q) (u : Q≤2*m)
    (h : H≤101*Q^4) : Q*F≤19417*Q^6*E+24*p := by
  have z := Nat.pow_le_pow_right q (show 0≤4 by decide)
  have t := Nat.pow_le_pow_right q (show 0≤5 by decide)
  rw [Nat.pow_zero] at z t
  have s := Nat.mul_le_mul_right E
    (Nat.mul_le_mul (Nat.mul_le_mul_left 12 (show 8*H+1≤809*Q^4 by omega))
      (show m+1≤2*Q by omega))
  have i := Nat.le_trans b.stop s
  rw [show 12*(809*Q^4)*(2*Q)*E=19416*(Q^5*E) by grind] at i
  have j := Nat.mul_le_mul_right E t
  rw [Nat.one_mul] at j
  have f := Nat.mul_le_mul_left Q (show F≤19417*(Q^5*E)+b.columns.length by
    have := b.exhaustive;omega)
  have a := Nat.mul_le_mul_right b.columns.length u
  have v := b.tall
  rw [show 2*m*b.columns.length=2*(m*b.columns.length) by grind] at a
  rw [show Q*(19417*(Q^5*E)+b.columns.length)=19417*Q^6*E+Q*b.columns.length by grind] at f
  omega

theorem B.estimate (b : B p E F H m) (q : 0<Q) (l : m≤Q) (u : Q≤2*m)
    (h : H≤101*Q^4) (t : E≤A*d) : Q*F≤19417*A*Q^6*d+24*p := by
  have r := Nat.mul_le_mul_left (19417*Q^6) t
  rw [show 19417*Q^6*(A*d)=19417*A*Q^6*d by grind] at r
  have := b.count q l u h
  omega

/-- Substitution and absorption. The 48 allows a fixed half of p to be moved. -/
theorem absorb (q : 0<Q) (c0 : 48*C≤c) (k : Q=c*P^10)
    (f : Q*F≤19417*A*Q^6*d+24*p) (g : p≤C*P^10*(d+F)) :
    p≤2*C*(1+19417*A*c^5)*P^60*d := by
  have u := Nat.mul_le_mul_right (P^10) c0
  rw [←k] at u
  have t : 0<P := by
    by_cases v : P=0
    · rw [v] at k;simp at k;omega
    omega
  -- A second scaling keeps the multiplier C in the estimate
  -- when c is chosen strictly larger than the absorption threshold.
  have f1 := Nat.mul_le_mul_left (C*P^10) f
  have g1 := Nat.mul_le_mul_left Q g
  have v := Nat.mul_le_mul_right p u
  rw [show 48*C*P^10*p=2*(C*P^10*(24*p)) by grind] at v
  rw [show Q*(C*P^10*(d+F))=Q*(C*P^10*d)+C*P^10*(Q*F) by grind] at g1
  rw [Nat.mul_add,show C*P^10*(19417*A*Q^6*d)=Q*(C*P^10*(19417*A*Q^5*d)) by grind] at f1
  have y : Q*p≤Q*(2*C*P^10*d+2*C*P^10*(19417*A*Q^5*d)) := by
    rw [show Q*(2*C*P^10*d+2*C*P^10*(19417*A*Q^5*d))=
      2*(Q*(C*P^10*d))+2*(Q*(C*P^10*(19417*A*Q^5*d))) by grind]
    omega
  have z := Nat.le_of_mul_le_mul_left y q
  have m := Nat.mul_le_mul_right d (Nat.mul_le_mul_left (2*C)
    (Nat.pow_le_pow_right t (show 10≤60 by decide)))
  rw [k, Nat.mul_pow,←Nat.pow_mul] at z
  rw [show 2*C*(1+19417*A*c^5)*P^60*d=2*C*P^60*d+2*C*P^10*(19417*A*(c^5*P^(10*5))*d) by
    rw [show P^60=P^10*P^(10*5) by rw [←Nat.pow_add]]
    grind]
  omega
#print axioms absorb
end Band
