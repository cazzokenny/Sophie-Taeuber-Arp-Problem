import Plus.BandPatch
namespace Band
set_option maxHeartbeats 1500000
variable {s p Δ k F N L C A P : Nat}
theorem one {a : Nat} (u : 0<a) (j : Nat) : 1≤a^j := by
  have v := Nat.pow_le_pow_right u (Nat.zero_le j);simpa using v

def growth (C A : Nat) := 1+C*(2+A)

/-- A finite statement with explicit constants for the analytic input and
    the missing-side input. -/
theorem shapes (e : p=s+Δ) (z : 0<P) (f : F≤k+Δ+A*N*P^2)
    (h : s≤C*P^10*(1+F+k)) :
    p≤growth C A*P^10*(1+Δ+k+N*P^2) := by
  let d := 1+Δ+k+N*P^2
  have u := Nat.mul_le_mul_left A (show N*P^2≤d by unfold d;omega)
  rw [←Nat.mul_assoc] at u
  have t : 1+F+k≤(2+A)*d := by rw [Nat.add_mul];unfold d at *;omega
  have v := Nat.mul_le_mul_left (C*P^10) t
  have w := Nat.mul_le_mul (one z 10) (show Δ≤d by unfold d;omega)
  change p≤growth C A*P^10*d
  rw [show growth C A*P^10*d=P^10*d+C*P^10*((2+A)*d) by unfold growth;grind]
  omega

/-- G is an arbitrary positive monotone integer scale, including a
    rounded logarithm. N is the positive upper rounding of the tile scale. -/
theorem side (G : Nat → Nat) (pos : ∀ x,0<G x) (mono : ∀ i j,i≤j → G i≤G j)
    (n : 0<N) (scale : N^2*p≤12*L^2) (e : p=s+Δ) (a : Δ≤1)
    (f : F≤0+Δ+A*N*(G N)^2) (h : s≤C*(G N)^10*(1+F+0)) :
    p^3≤12*(3*growth C A)^2*(G p)^24*L^2 := by
  have u : p≤3*growth C A*N*(G p)^12 := by
    by_cases r : N≤p
    · have y := shapes e (pos N) f h
      have k := Nat.mul_le_mul (show 1≤N by omega) (one (pos N) 2)
      have j := Nat.mul_le_mul_left (growth C A*(G N)^10)
        (show 1+Δ+0+N*(G N)^2≤3*(N*(G N)^2) by omega)
      have m := Nat.le_trans y j
      rw [show growth C A*(G N)^10*(3*(N*(G N)^2))=3*growth C A*N*(G N)^12 by grind] at m
      exact Nat.le_trans m (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mono N p r) 12))
    have k := Nat.mul_le_mul (Nat.mul_le_mul (show 1≤3*growth C A by unfold growth;omega)
      (show p≤N by omega)) (one (pos p) 12)
    simpa using k
  have t := Nat.mul_le_mul_right p (Nat.pow_le_pow_left u 2)
  have m := Nat.mul_le_mul_left ((3*growth C A)^2*(G p)^24) scale
  rw [show p^3=p^2*p by grind]
  apply Nat.le_trans t
  rw [show (3*growth C A*N*(G p)^12)^2*p=(3*growth C A)^2*(G p)^24*(N^2*p) by grind]
  apply Nat.le_trans m;exact Nat.le_of_eq (by grind)
#print axioms shapes
#print axioms side

variable {α β : Type} {D h J K R : Nat}
theorem patchShapes (g : Graph α β) (x : Patch α P h D J) (H : Regular g x)
    (z : 0<P) (a : h≤R*P^3) (cost : D≤K*(1+F+k)) :
    g.classes.length≤(1+coeff R J*K)*P^10*(1+F+k) := by
  have u := neighbourhood g x H z a
  have v := Nat.mul_le_mul_left (coeff R J*P^10) cost
  have w := Nat.mul_le_mul (one z 10) (show 1≤1+F+k by omega)
  rw [show (1+coeff R J*K)*P^10*(1+F+k)=P^10*(1+F+k)+coeff R J*P^10*(K*(1+F+k)) by grind]
  omega

theorem patchSide (G : Nat → Nat) (pos : ∀ x,0<G x) (mono : ∀ i j,i≤j → G i≤G j)
    (n : 0<N) (scale : N^2*p≤12*L^2) (g : Graph α β)
    (x : Patch α (G N) h D J) (H : Regular g x)
    (a : h≤R*(G N)^3) (cost : D≤K*(1+F+0))
    (e : p=g.classes.length+Δ) (d : Δ≤1) (f : F≤0+Δ+A*N*(G N)^2) :
    p^3≤12*(3*growth (1+coeff R J*K) A)^2*(G p)^24*L^2 :=
  side G pos mono n scale e d f (patchShapes g x H (pos N) a cost)
#print axioms patchSide
end Band
