import Plus.Step68Primitive
namespace Height68
set_option maxHeartbeats 1800000
variable {H a b c k n p m D J K C M N : Nat}

/-- A majorant for recursive row expansion. Entries record coefficient
    norms and the bounds on the corresponding minors. -/
def cost (l : List (Nat × Nat)) := (l.map fun z => z.1*z.2).sum
def rowSum (l : List (Nat × Nat)) := (l.map Prod.fst).sum
inductive Expansion (H : Nat) : Nat → Nat → Prop where
  | leaf : Expansion H 0 1
  | row {d t} {l : List (Nat × Nat)} : rowSum l≤H →
      (∀ z∈l, Expansion H d z.2) → t≤cost l → Expansion H (d+1) t

theorem weighted (l : List (Nat × Nat)) (h : ∀ z∈l, z.2≤c) : cost l≤rowSum l*c := by
  induction l with
  | nil => simp [cost,rowSum]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    have g := Nat.mul_le_mul_left x.1 h.1
    have t := ih h.2
    simp only [cost,rowSum,List.map_cons,List.sum_cons,Nat.add_mul] at *
    omega

theorem minor (e : Expansion H N a) : a≤H^N := by
  induction e with
  | leaf => simp
  | @row d t l h _ q ih =>
    have g := Nat.le_trans q (weighted l ih)
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.le_trans g (Nat.mul_le_mul_right _ h)

def scaleBound (m : Nat) := 6^((m+1)/2)
def rowBound (p K : Nat) := (2+7*p^2)*K^2

theorem cramer (q : D^2≤6^m) : D≤scaleBound m := by
  by_cases h : D≤scaleBound m
  · exact h
  have t := Nat.pow_lt_pow_left (Nat.lt_of_not_ge h) (by decide : 2≠0)
  unfold scaleBound at t
  rw [←Nat.pow_mul] at t
  have z := Nat.pow_le_pow_right (show 0<6 by decide) (show m≤((m+1)/2)*2 by omega)
  omega

theorem rowEstimate (z : 0<K) (u : C≤K) (v : b≤p*K) (w : c≤7*(p*K)^2) :
    max (p*C+b) (2*C^2+c)≤rowBound p K := by
  have g : K≤K^2 := by
    have := Nat.mul_le_mul_left K z
    rw [Nat.pow_two];omega
  have i := Nat.mul_le_mul_left p u
  have t := Nat.mul_le_mul_left (2*p) g
  have l : 2*p≤2+7*p^2 := by
    have r : p≤p^2 := by
      by_cases e : p=0
      · subst p;decide
      have := Nat.mul_le_mul_left p (show 1≤p by omega)
      rw [Nat.pow_two];omega
    omega
  have j := Nat.mul_le_mul_right (K^2) l
  have a := Nat.pow_le_pow_left u 2
  rw [Nat.mul_pow] at w
  unfold rowBound;rw [Nat.add_mul] at j ⊢
  rw [Nat.max_le];constructor <;> grind

theorem normBound {i : Int} (e : Expansion H N a) (t : i.natAbs≤2^N*a)
    (q : (M:Int)∣i) (z : i≠0) (h : H≤rowBound p K) : M≤(2*rowBound p K)^N := by
  have d := Int.natAbs_dvd_natAbs.mpr q
  rw [Int.natAbs_natCast] at d
  have l := Nat.le_of_dvd (by omega) d
  rw [Nat.mul_pow]
  exact Nat.le_trans l (Nat.le_trans t (Nat.mul_le_mul_left _
    (Nat.le_trans (minor e) (Nat.pow_le_pow_left h N))))
end Height68
