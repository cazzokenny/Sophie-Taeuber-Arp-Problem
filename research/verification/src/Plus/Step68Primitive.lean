import Std
namespace Height68
set_option maxHeartbeats 1600000
/-- Coefficients of a polynomial in a translation parameter, indexed
    by the remaining monomials. The multiplier is Z.u + τ t. -/
abbrev Coefs (I : Type) := Nat → I → Int
variable {I : Type} {M d n : Nat} {τ : Int} {op : (I → Int) → I → Int} {P : Coefs I}

def multiple (M : Nat) (v : I → Int) := ∀ i, (M:Int)∣v i
def bounded (n : Nat) (P : Coefs I) := ∀ j, n≤j → P j=fun _ => 0
def step (op : (I → Int) → I → Int) (τ : Int) (P : Coefs I) : Coefs I
  | 0 => op (P 0)
  | j+1 => fun i => τ*P j i+op (P (j+1)) i
def iterate (op : (I → Int) → I → Int) (τ : Int) (P : Coefs I) : Nat → Coefs I
  | 0 => P
  | d+1 => step op τ (iterate op τ P d)

theorem finite (z : op (fun _ => 0)=fun _ => 0) (b : bounded n P) :
    bounded (n+d) (iterate op τ P d) := by
  induction d with
  | zero => exact b
  | succ d ih =>
    intro i k
    cases i with
    | zero => omega
    | succ j =>
      funext x
      rw [iterate,step,ih j (by omega),ih (j+1) (by omega),z];simp

theorem primitive (u : (M:Int)∣τ-1)
    (h : ∀ v, multiple M v → multiple M (op v))
    (b : bounded n P) (e : ∀ j, multiple M (step op τ P j)) : ∀ j, multiple M (P j) := by
  have g : ∀ k j, n≤j+k → multiple M (P j) := by
    intro k
    induction k with
    | zero =>
      intro j w i;rw [b j (by omega)];exact Int.dvd_zero _
    | succ k ih =>
      intro j w i
      have a := Int.dvd_sub (e (j+1) i) (h _ (ih (j+1) (by omega)) i)
      rw [step,Int.add_sub_cancel] at a
      have q := Int.dvd_sub a (show (M:Int)∣(τ-1)*P j i from Int.dvd_mul_of_dvd_left u)
      rwa [show τ*P j i-(τ-1)*P j i=P j i by grind] at q
  exact fun j => g n j (by omega)

theorem cancelPower (u : (M:Int)∣τ-1) (z : op (fun _ => 0)=fun _ => 0)
    (h : ∀ v, multiple M v → multiple M (op v))
    (b : bounded n P) (e : ∀ j, multiple M (iterate op τ P d j)) :
    ∀ j, multiple M (P j) := by
  induction d with
  | zero => exact e
  | succ d ih =>
    apply ih
    exact primitive u h (finite z b) e

/-- An identity after clearing M^d. The lower T-powers supply a factor M.
    At t=0 the coefficients of P agree with the unshifted leading part. -/
theorem leading {R : Coefs I} (u : (M:Int)∣τ-1) (z : op (fun _ => 0)=fun _ => 0)
    (h : ∀ v, multiple M v → multiple M (op v)) (b : bounded n P)
    (e : ∀ j i, iterate op τ P d j i+M*R j i=0) (i : I) :
    (M:Int)∣P 0 i := by
  have g : ∀ j, multiple M (iterate op τ P d j) := by
    intro j k
    exact ⟨-R j k,by have := e j k;grind⟩
  exact cancelPower u z h b g 0 i
end Height68
