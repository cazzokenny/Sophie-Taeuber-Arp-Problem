import Poly.Tail
/-!
Study 07. The two arms use the same two-step recurrence.
Take a common positive integer scale for all lengths. For both tables
the finite gaps imply a separation statement for every m at least 260.
The recurrence and the comparison estimates on g are hypotheses.
-/
namespace Poly.Lengths

theorem splitCount (N : Nat) (a : 73 ≤ N) (odd : N % 2 = 1)
    (cop : N % 3 ≠ 0) :
    ∃ m, 24 ≤ m ∧ N = 3*m + 1 + m%2 := by
  refine ⟨N/3, ?_⟩
  omega

theorem widthGap (m r : Nat) (lo : 260 ≤ m) (hi : r ≤ 2) :
    384*(3*m+r) < 385*(3*m) := by omega

def ArmLaw (u : Nat → Nat) : Prop :=
  ∀ k, 2 ≤ k → k+2 ≤ 25 → u (k+2)*k = u k*(k+1)

theorem ratioTransport (u : Nat → Nat) (law : ArmLaw u) (q : Fr)
    (j t : Nat) (lo : 2 ≤ j) (hi : j+2*t ≤ 25) :
    (up q j t).1 * q.2 * u j = (up q j t).2 * q.1 * u (j+2*t) := by
  induction t with
  | zero => simp [up, Nat.mul_comm]
  | succ t ih =>
    have old := ih (by omega)
    have next := law (j+2*t) (by omega) (by omega)
    rw [show j+2*(t+1) = j+2*t+2 by omega]
    simp only [up, mul]
    calc
      _ = ((up q j t).1 * q.2 * u j) * (j+2*t+1) := by ac_rfl
      _ = (up q j t).2 * q.1 * (u (j+2*t) * (j+2*t+1)) := by
        rw [old, Nat.mul_assoc]
      _ = _ := by rw [← next]; ac_rfl

theorem denominator (q : Fr) (pos : 0 < q.2) (j t : Nat) (lo : 2 ≤ j) :
    0 < (up q j t).2 := by
  induction t with
  | zero => exact pos
  | succ t ih => exact Nat.mul_pos ih (by omega : 0 < j+2*t)

theorem rejectRatio (m : Nat) (hm : 260 ≤ m) (x : Fr) (hx : away x)
    (den : 0 < x.2) (u g : Nat)
    (low : (m-1)*u < m*g) (high : m*g < (m+1)*u) :
    x.1*u ≠ x.2*g := by
  intro eq
  have hu : 0 < u := by
    by_cases h : u = 0
    · simp [h] at high
    · omega
  have scale : m*g*x.2 = m*x.1*u := by
    calc
      _ = m * (x.2*g) := by ac_rfl
      _ = _ := by rw [← eq, Nat.mul_assoc]
  rcases tail m hm hx with h|h
  · have h1 := Nat.mul_lt_mul_of_pos_right h hu
    have h2 := Nat.mul_lt_mul_of_pos_right high den
    rw [scale, show (m+1)*u*x.2=(m+1)*x.2*u by ac_rfl] at h2
    exact Nat.lt_asymm h1 h2
  · have h1 := Nat.mul_lt_mul_of_pos_right h hu
    have h2 := Nat.mul_lt_mul_of_pos_right low den
    rw [scale, show (m-1)*u*x.2=(m-1)*x.2*u by ac_rfl] at h2
    exact Nat.lt_asymm h1 h2

theorem rejectLabel (m : Nat) (hm : 260 ≤ m) (u : Nat → Nat) (law : ArmLaw u)
    (q : Fr) (pos : 0 < q.2) (j t g : Nat) (lo : 2 ≤ j)
    (hi : j+2*t ≤ 25) (hx : away (up q j t))
    (low : (m-1)*u j < m*g) (high : m*g < (m+1)*u j) :
    q.1 * u (j+2*t) ≠ q.2 * g := by
  intro hit
  apply rejectRatio m hm _ hx (denominator q pos j t lo) _ _ low high
  apply Nat.eq_of_mul_eq_mul_left pos
  calc
    _ = (up q j t).1 * q.2 * u j := by ac_rfl
    _ = (up q j t).2 * q.1 * u (j+2*t) := ratioTransport u law q j t lo hi
    _ = _ := by rw [Nat.mul_assoc, hit]; ac_rfl

theorem sameParity (m : Nat) (hm : 260 ≤ m) (u : Nat → Nat) (law : ArmLaw u)
    (i j g : Nat) (q : Fr)
    (table : (i = 24 ∧ q ∈ widths) ∨ (i = 25 ∧ q ∈ heights))
    (lo : 2 ≤ j) (hi : j ≤ i) (par : j % 2 = i % 2)
    (low : (m-1)*u j < m*g) (high : m*g < (m+1)*u j) :
    q.1 * u i ≠ q.2 * g := by
  have h : i = 24 ∨ i = 25 := table.imp And.left And.left
  let t := (i-j)/2
  have te : j+2*t=i := by dsimp [t]; omega
  have ht : t ∈ List.range 12 := by rw [List.mem_range]; dsimp [t]; omega
  have mem : q ∈ widths ++ heights := List.mem_append.mpr (table.imp And.right And.right)
  have ep := (extremal.left q mem).left
  simp only [positive, Bool.and_eq_true, decide_eq_true_eq] at ep
  have ht' : away (up q j t) := by
    rcases table with ⟨rfl, hw⟩ | ⟨rfl, hh⟩
    · have ha := lastComparisons.left q hw t ht
      rwa [show 24-2*t=j by omega] at ha
    · have ha := lastComparisons.right q hh t ht
      rwa [show 25-2*t=j by omega] at ha
  have hh := rejectLabel m hm u law q ep.right j t g lo (by omega) ht' low high
  rwa [te] at hh
#print axioms splitCount
#print axioms widthGap
#print axioms sameParity

/-- A common scaling clears the denominators in f_j = 1 + λ/j.
    This definition uses the two-step recurrence for g_j/u_j. -/
structure RatioLaw (u g F : Nat → Nat) (s : Nat) : Prop where
  pos : ∀ k, 2 ≤ k → k ≤ s → 0 < u k ∧ 0 < F k
  mono : ∀ k, 2 ≤ k → k < s → F (k+1) ≤ F k
  step : ∀ k, 2 ≤ k → k+2 ≤ s →
    g k * u (k+2) * F (k+1) = g (k+2) * u k * F k

theorem propagate (m : Nat) (u g F : Nat → Nat) (s : Nat)
    (law : RatioLaw u g F s)
    (a : (m-1)*u s < m*g s) (b : m*g s*F 2 < (m+1)*u s*F s)
    (j t : Nat) (lo : 2 ≤ j) (endp : j+2*t=s) :
    (m-1)*u j < m*g j ∧ m*g j*F 2 < (m+1)*u j*F j := by
  induction t generalizing j with
  | zero =>
    rw [show j=s by omega]
    exact ⟨a,b⟩
  | succ t ih =>
    have recu := ih (j+2) (by omega) (by omega)
    have stp := law.step j lo (by omega)
    have h1 := law.mono j lo (by omega)
    have h2 := law.mono (j+1) (by omega) (by omega)
    have pj := law.pos j lo (by omega)
    have pm := law.pos (j+1) (by omega) (by omega)
    have pk := law.pos (j+2) (by omega) (by omega)
    constructor
    · apply Nat.lt_of_mul_lt_mul_right (a := u (j+2) * F (j+1))
      calc
        _ = (m-1)*u (j+2)*(u j*F (j+1)) := by ac_rfl
        _ < m*g (j+2)*(u j*F (j+1)) :=
          Nat.mul_lt_mul_of_pos_right recu.left (Nat.mul_pos pj.left pm.right)
        _ ≤ m*g (j+2)*(u j*F j) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
        _ = m*(g (j+2)*u j*F j) := by ac_rfl
        _ = _ := by rw [← stp]; ac_rfl
    · apply Nat.lt_of_mul_lt_mul_right (a := u (j+2) * F (j+1))
      calc
        _ = m*F 2*(g j*u (j+2)*F (j+1)) := by ac_rfl
        _ = m*g (j+2)*F 2*(u j*F j) := by rw [stp]; ac_rfl
        _ < (m+1)*u (j+2)*F (j+2)*(u j*F j) :=
          Nat.mul_lt_mul_of_pos_right recu.right (Nat.mul_pos pj.left pj.right)
        _ ≤ (m+1)*u (j+2)*F (j+1)*(u j*F j) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
        _ = _ := by ac_rfl

theorem monotoneFromTwo (m : Nat) (F : Nat → Nat)
    (mono : ∀ k, 2 ≤ k → k < m → F (k+1) ≤ F k)
    (i : Nat) (lo : 2 ≤ i) (hi : i ≤ m) : F i ≤ F 2 := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases eq : i+1=2
    · simp [eq]
    · exact Nat.le_trans (mono i (by omega) hi) (ih (by omega) (by omega))

theorem rejectFromTop (m : Nat) (hm : 260 ≤ m) (u g F : Nat → Nat)
    (s : Nat) (law : RatioLaw u g F s) (arm : ArmLaw u)
    (a : (m-1)*u s < m*g s) (b : m*g s*F 2 < (m+1)*u s*F s)
    (i j : Nat) (q : Fr)
    (table : (i = 24 ∧ q ∈ widths) ∨ (i = 25 ∧ q ∈ heights))
    (lo : 2 ≤ j) (hi : j ≤ i) (par : j % 2 = i % 2)
    (sj : j ≤ s) (pair : j % 2 = s % 2) :
    q.1 * u i ≠ q.2 * g j := by
  have z := propagate m u g F s law a b j ((s-j)/2) lo (by omega)
  have bound := monotoneFromTwo s F law.mono j lo sj
  apply sameParity m hm u arm i j (g j) q table lo hi par z.left
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le z.right
    (Nat.mul_le_mul_left _ bound))

#print axioms propagate
#print axioms rejectFromTop

/-- Clear denominators of both one-step laws. For the arms the product
    is proportional to k. For the clipped box it is proportional to k F_k,
    where k F_k = A k + B after one common positive scaling. -/
structure CutData (u g F : Nat → Nat) (s : Nat) where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  hc : 0 < c
  he : 0 < e
  pos : ∀ k, 2 ≤ k → k ≤ s → 0 < u k ∧ 0 < g k ∧ 0 < F k
  factors : ∀ k, 2 ≤ k → k ≤ s → k * F k = a*k + b
  rect : ∀ k, 2 ≤ k → k < s → c * u k * u (k+1) = d * k
  clip : ∀ k, 2 ≤ k → k < s → e * g k * g (k+1) = f * k * F k

namespace CutData
variable {u g F : Nat → Nat} {s : Nat} (dat : CutData u g F s)
include dat
theorem rectangular (k : Nat) (hk : 2 ≤ k) (hs : k+2 ≤ s) :
    u (k+2)*k = u k*(k+1) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos dat.hc
    (dat.pos (k+1) (by omega) (by omega)).left)
  calc
    _ = dat.c*u (k+1)*u (k+2)*k := by ac_rfl
    _ = dat.c*u k*u (k+1)*(k+1) := by
      rw [dat.rect (k+1) (by omega) (by omega), dat.rect k hk (by omega)]
      ac_rfl
    _ = _ := by ac_rfl

theorem ratio : RatioLaw u g F s := by
  constructor
  · intro k hk hs
    exact ⟨(dat.pos k hk hs).left,(dat.pos k hk hs).right.right⟩
  · intro k hk hs
    have h := dat.factors k hk (by omega)
    have l := dat.factors (k+1) (by omega) hs
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k*(k+1) by exact Nat.mul_pos (by omega) (by omega))
    calc
      _ = k*(dat.a*(k+1)+dat.b) := by rw [← l]; ac_rfl
      _ ≤ (k+1)*(dat.a*k+dat.b) := by grind
      _ = _ := by rw [← h]; ac_rfl
  · intro k hk hs
    have step : g (k+2)*k*F k = g k*(k+1)*F (k+1) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos dat.he
        (dat.pos (k+1) (by omega) (by omega)).right.left)
      calc
        _ = dat.e*g (k+1)*g (k+2)*k*F k := by ac_rfl
        _ = dat.e*g k*g (k+1)*(k+1)*F (k+1) := by
          rw [dat.clip (k+1) (by omega) (by omega), dat.clip k hk (by omega)]
          ac_rfl
        _ = _ := by ac_rfl
    apply Nat.eq_of_mul_eq_mul_left (show 0 < k by omega)
    calc
      _ = g k * (u (k+2)*k) * F (k+1) := by ac_rfl
      _ = g k * (k+1) * F (k+1) * u k := by rw [dat.rectangular k hk hs]; ac_rfl
      _ = _ := by rw [← step]; ac_rfl

theorem separation (m : Nat) (hm : 260 ≤ m) (long : 25 ≤ s)
    (a : (m-1)*u s < m*g s) (b : m*g s*F 2 < (m+1)*u s*F s)
    (i j : Nat) (q : Fr)
    (table : (i = 24 ∧ q ∈ widths) ∨ (i = 25 ∧ q ∈ heights))
    (lo : 2 ≤ j) (hi : j ≤ i) (par : j % 2 = i % 2)
    (pair : j % 2 = s % 2) :
    q.1 * u i ≠ q.2 * g j := by
  have alt : i=24 ∨ i=25 := table.imp And.left And.left
  have law : ArmLaw u := fun k h e => dat.rectangular k h (by omega)
  exact rejectFromTop m hm u g F s dat.ratio law a b i j q table lo hi par (by omega) pair
end CutData
#print axioms CutData.separation
end Poly.Lengths
