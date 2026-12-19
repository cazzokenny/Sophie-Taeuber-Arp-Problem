import Plus.More67Binom
namespace More67
set_option maxHeartbeats 1500000
variable {n t l z : Nat}

theorem bernoulli (h : t≤n+1) : (n+1-t)*(n+1)^t ≤ (n+1)*n^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have m : (n+1-(t+1))*(n+1) ≤ (n+1-t)*n := by
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : t≤n)
      rw [show t+u+1-(t+1)=u by omega,show t+u+1-t=u+1 by omega]
      grind
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm ((n+1)^t),←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ m)
      (by rw [Nat.mul_right_comm];exact Nat.mul_le_mul_right n (ih (by omega)))

theorem half (h : 2*t≤n+1) : (n+1)^t ≤ 2*n^t := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<n+1)
  calc
    _ ≤ (2*(n+1-t))*(n+1)^t := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2*((n+1)*n^t) := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left 2 (bernoulli (by omega))
    _ = _ := by ac_rfl

theorem four (n : Nat) : (n+1)^n ≤ 4*n^n := by
  have m := Nat.mul_le_mul (half (t:=n/2) (n:=n) (by omega))
    (half (t:=n-n/2) (n:=n) (by omega))
  rw [←Nat.pow_add,show n/2+(n-n/2)=n by omega] at m
  refine Nat.le_trans m (Nat.le_of_eq ?_)
  rw [Nat.mul_mul_mul_comm,←Nat.pow_add,show n/2+(n-n/2)=n by omega]

theorem facBound (t : Nat) : t^t ≤ 4^t*fac t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [Nat.pow_succ,Nat.pow_succ,fac]
    apply Nat.le_trans (Nat.mul_le_mul_right (t+1)
      (Nat.le_trans (four t) (Nat.mul_le_mul_left 4 ih)))
    exact Nat.le_of_eq (by ac_rfl)

theorem smooth (n t : Nat) : t^t * choose n t ≤ (4*n)^t := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (facBound t))
  rw [Nat.mul_assoc,←downEq,Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (downBound n t)

theorem localChoose (hl : l≤t) (h : (4*n)^32 ≤ l^32*2^z) (hp : 0<t) :
    choose n t ^ 32 ≤ 2^(z*t) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<(t^t)^32 from Nat.pow_pos (Nat.pow_pos hp))
  calc
    _ = (t^t * choose n t)^32 := (Nat.mul_pow _ _ _).symm
    _ ≤ ((4*n)^t)^32 := Nat.pow_le_pow_left (smooth _ _) _
    _ = ((4*n)^32)^t := by rw [←Nat.pow_mul,Nat.mul_comm t, Nat.pow_mul]
    _ ≤ (l^32*2^z)^t := Nat.pow_le_pow_left h t
    _ ≤ (t^32*2^z)^t := Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl 32)) t
    _ = _ := by rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm 32 t]
end More67
