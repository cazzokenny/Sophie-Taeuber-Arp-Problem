import Plus.RectFrame
open Contact Poly Peel
namespace Rect
set_option maxHeartbeats 950000
def fact : Nat → Nat
 | 0 => 1
 | j+1 => (j+1)*fact j
theorem factPos (n : Nat) : 0<fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n h => exact Nat.mul_pos (by omega) h

theorem productFact (m n : Nat) : product false (m+1) n*fact m=fact (m+n) := by
  induction n generalizing m with
  | zero => simp [product]
  | succ n ih =>
    rw [product,show price false (m+1)=m+1 by simp [price],
      show m+(n+1)=m+1+n by omega,←ih (m+1),fact];grind
theorem factorial (m n : Nat) : product false (m+1) n=fact (m+n)/fact m :=
  (Nat.div_eq_of_eq_mul_left (factPos _) (productFact _ _).symm).symm
theorem shift (m n : Nat) : product false m n*(m+n)=product false (m+1) n*m := by
  induction n generalizing m with
  | zero => simp [product]
  | succ n ih =>
    rw [product,product,show m+(n+1)=m+1+n by omega]
    have := ih (m+1)
    simp only [price,Bool.false_eq_true,false_and,if_false]
    calc
      _ = m*(product false (m+1) n*(m+1+n)) := by grind
      _ = _ := by rw [this];grind

variable {M m q : Nat} {u v : Rat} {ts : List Box}
theorem Notch.lower (h : Notch M m u v ts) (p : IsPrime q) :
    O q (↑(product false (m+1) ts.length)*u) := by
  have x := h.flip.upper p
  rw [List.length_map] at x
  apply O.change x
  have t := shift m ts.length;rw [h.size] at t
  have f := congrArg (fun i : Nat => (i:Rat)) t
  simp only [Rat.natCast_mul] at f
  have d := Rat.mul_inv_cancel v (by have := h.second;grind)
  have e := Rat.natCast_pos.mpr h.positive
  let A : Rat := product false m ts.length
  let B : Rat := product false (m+1) ts.length
  have e1 : A*M=B*m := f
  have j : A*v⁻¹*m=B*u*m := by
    calc
      _ = A*v⁻¹*(M*u*v) := by rw [h.ratio]
      _ = (A*M)*u*(v*v⁻¹) := by grind
      _ = B*u*m := by rw [e1,d];grind
  exact canc e j

/-- The two local integrality assertions are equivalent to the upper
and lower bounds on the exponent of q in R, respectively. -/
def factorialBounds (q M m : Nat) (R : Rat) :=
  O q ((↑(fact (M-1)/fact (m-1)):Rat)*R⁻¹) ∧ O q ((↑(fact M/fact m):Rat)*R)

theorem Notch.side (h : Notch M m u v ts) (p : IsPrime q) : factorialBounds q M m u := by
  have a := h.upper p
  have b := h.lower p
  have lo := h.positive
  have top := h.size
  have e : product false m ts.length=fact (M-1)/fact (m-1) := by
    have l := factorial (m-1) ts.length
    rw [show m-1+1=m by omega,show m-1+ts.length=M-1 by omega] at l
    exact l
  rw [e] at a
  rw [factorial,top] at b
  exact ⟨a,b⟩

/-- Study 18, Theorem D, for arbitrary rational coverings of a corner complement. -/
theorem theoremD (h : Notch M m u v ts) (p : IsPrime q) :
    factorialBounds q M m u ∧ factorialBounds q M m v :=
  ⟨h.side p,h.flip.side p⟩
#print axioms theoremD
end Rect
