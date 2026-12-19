import Plus.RowEstimate
open Poly
namespace Rows35
set_option maxHeartbeats 1700000
variable {p M e D s n K W q : Nat}

/-- An explicit form of the cube-root bound. Choose a threshold using the
    count itself. This saves one factor of the divisor maximum after cubing. -/
theorem cubic (t : 2*p*n^2≤q) (f : s≤n*W)
    (h : ∀ m : Nat, 0<m → s≤(m-1)*W+K*((q+2*p*m^2)/(4*p*m^2))) :
    p*s^3≤4*W^2*K*q := by
  by_cases low : s≤2*K
  · have w := Nat.mul_le_mul (Nat.mul_le_mul_left p (Nat.pow_le_pow_left f 2)) low
    have u := Nat.mul_le_mul_left (W^2*K) t
    grind
  have wp : 0<W := by
    by_cases a : W=0
    · rw [a,Nat.mul_zero] at f;omega
    omega
  let m := s/(2*W)+1
  have pos : 0<m := Nat.succ_pos _
  have a : 2*((m-1)*W)≤s := by
    have b := Nat.div_mul_le_self s (2*W)
    rw [←Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc] at b
    exact b
  have b : s<2*W*m := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0<2*W)).mp (Nat.lt_succ_self _)
  let z := (q+2*p*m^2)/(4*p*m^2)
  have k : s≤(m-1)*W+K*z := h m pos
  have y : s≤2*(K*z) := by omega
  have u := Nat.mul_le_mul_right (2*p*m^2) y
  have v := Nat.mul_le_mul_left K (Nat.div_mul_le_self (q+2*p*m^2) (4*p*m^2))
  have w := Nat.mul_le_mul_right (p*m^2) (show 2*K≤s by omega)
  have r : p*m^2*s≤K*q := by
    change K*(z*(4*p*m^2))≤_ at v
    grind
  have j := Nat.mul_le_mul_left (p*s) (Nat.pow_le_pow_left (Nat.le_of_lt b) 2)
  have d := Nat.mul_le_mul_left (4*W^2) r
  grind

/-- A literal minimum, attained at a positive integer. -/
def Optimal (p M D K n J : Nat) :=
  ∃ m : Nat, 0<m ∧ J=min (n*V (H p M D)) ((m-1)*V (H p M D)+K*perRow p M D m) ∧
  ∀ t : Nat, 0<t → J≤(t-1)*V (H p M D)+K*perRow p M D t

theorem optimum (p M D K n : Nat) : ∃ J, Optimal p M D K n J := by
  let cost := fun m => (m-1)*V (H p M D)+K*perRow p M D m
  obtain ⟨a,⟨m,h,rfl⟩,w⟩ := Zig.minimum (P:=fun j => ∃ m, 0<m ∧ j=cost m)
    ⟨cost 1,1,by decide,rfl⟩
  refine ⟨min (n*V (H p M D)) (cost m),m,h,rfl,?_⟩
  intro t b
  exact Nat.le_trans (Nat.min_le_right _ _)
    (Nat.le_of_not_lt (fun l => w (cost t) l ⟨t,b,rfl⟩))

theorem estimate (hp : IsPrime p) (big : 11≤p) {xs : List Piece} {rows : List (List Piece)}
    (f : Ready p e D M xs) (d : Distinct xs) (sub : ∀ x∈xs, x∈rows.flatten)
    (fit : ∀ t∈rows.flatten, Fits p (p^e*M) t) (g : ∀ r∈rows, Run r)
    (k : rows.length≤K) :
    (∃ n J, 2*p*n^2≤Q p M D ∧ Q p M D<2*p*(n+1)^2 ∧
      Optimal p M D K n J ∧ xs.length≤J) ∧
    p*xs.length^3≤4*(V (H p M D))^2*K*Q p M D := by
  have pp : 0<p := by omega
  obtain ⟨n,l,u⟩ := floorExists pp (Q p M D)
  have a := squareCount hp big f d u
  have b := fun m (w : 0<m) => byThreshold hp big w f d sub fit g k
  refine ⟨?_,cubic l a b⟩
  obtain ⟨J,w⟩ := optimum p M D K n
  refine ⟨n,J,l,u,w,?_⟩
  obtain ⟨m,h,r,_⟩ := w
  rw [r];exact Nat.le_min.mpr ⟨a,b m h⟩
end Rows35
