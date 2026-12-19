import Std
namespace Exchange68
set_option maxHeartbeats 1600000
variable {n f s t D : Nat}

theorem smallStep (h : 2*(n+1)*f≤s+f) :
    n*(s+f)^2≤(n+1)*s^2 ∧ n*(s+f)≤(n+1)*s := by
  have g := Nat.mul_le_mul_right (s+f) h
  have l : n*f^2≤2*n*f^2 := by rw [Nat.mul_assoc];omega
  have j : f^2≤2*f^2 := by omega
  grind

theorem extend (p : 0<n) (h : n*t^2≤(n+1)*s^2) (k : n*t≤(n+1)*s)
    (g : s^15≤D*n^13) : t^15≤D*(n+1)^13 := by
  have a := Nat.mul_le_mul (Nat.pow_le_pow_left h 7) k
  have eq (x y : Nat) : (x*y^2)^7*(x*y)=x^8*y^15 := by
    rw [Nat.mul_pow,←Nat.pow_mul,Nat.pow_succ x 7,Nat.pow_succ y 14]
    ac_rfl
  rw [eq,eq] at a
  have v := Nat.le_trans a (Nat.mul_le_mul_left ((n+1)^8) g)
  have e := Nat.mul_le_mul_right (n^8) (Nat.pow_le_pow_left (show n≤n+1 by omega) 5)
  have m := Nat.mul_le_mul_left ((n+1)^8*D) e
  rw [←Nat.pow_add n 5 8,←Nat.mul_assoc] at m
  have r := Nat.le_trans v (by
    rw [←Nat.mul_assoc ((n+1)^8) D (n^13)]
    exact m)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos p (n:=8))
  rw [show (n+1)^13=(n+1)^8*(n+1)^5 from Nat.pow_add _ 8 5]
  exact Nat.le_trans r (Nat.le_of_eq (by ac_rfl))

theorem largeStep (h : s+f≤2*(n+1)*f) (q : f^15*(n+1)^2≤D) :
    (s+f)^15≤2^15*D*(n+1)^13 := by
  have t := Nat.pow_le_pow_left h 15
  rw [Nat.mul_pow,Nat.mul_pow,show (n+1)^15=(n+1)^2*(n+1)^13 from Nat.pow_add _ 2 13] at t
  have w := Nat.mul_le_mul_right ((n+1)^13) (Nat.mul_le_mul_left (2^15) q)
  exact Nat.le_trans t (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) w)

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => total f i+f (i+1)

theorem weighted {f : Nat → Nat} (h : ∀ i, 0<i → i≤n → f i^15*i^2≤D) :
    total f n ^15≤2^15*D*n^13 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total]
    have z := h (n+1) (by omega) (Nat.le_refl _)
    by_cases a : total f n+f (n+1)≤2*(n+1)*f (n+1)
    · exact largeStep a z
    have p : 0<n := by
      by_cases l : n=0
      · subst n;simp only [total] at a;omega
      omega
    obtain ⟨x,y⟩ := smallStep (Nat.le_of_not_ge a)
    exact extend p x y (ih fun j u v => h j u (by omega))
end Exchange68
