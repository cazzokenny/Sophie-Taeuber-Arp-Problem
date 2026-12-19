import Plus.More67Prime

/-! A list of primes can be used throughout a range. The second check
counts only primes whose forced factor is present over the whole band. -/
namespace More67
open Narrow Poly
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {a b q x c : Nat}

def midPrime (q : Nat) : Bool :=
  if Nat.blt 1301 q then bigPrime q else
    Nat.blt 40 q && Nat.blt q 1302 && (Nat.gcd q (fac 40)==1)

theorem midPrime_ok (h : midPrime q=true) : IsPrime q := by
  unfold midPrime at h
  split at h
  · exact bigPrime_ok h
  simp only [Bool.and_eq_true,Nat.blt_eq,beq_iff_eq] at h
  have large {d : Nat} (l : 1<d) (m : d∣q) : 40<d := by
    by_cases z : d≤40
    · have b := Nat.dvd_gcd m (facHit (by omega) z)
      rw [h.2] at b
      have := Nat.eq_one_of_dvd_one b;omega
    omega
  refine ⟨by omega,?_⟩
  intro d f g e
  have v := Nat.dvd_of_mod_eq_zero e
  have t := large f v
  obtain ⟨z,rfl⟩ := v
  have l : 1<z := by
    by_cases u : z≤1
    · have := Nat.mul_le_mul_left d u;omega
    omega
  have u := large l (Nat.dvd_mul_left z d)
  have := Nat.mul_le_mul t u
  omega

def good (c q : Nat) :=
  midPrime q && (q%2==1) && Nat.blt q 2000000 && nonSq q (24*c*prime)

structure Lot where
  start : Nat
  stop : Nat
  lower : Nat
  power : Nat
  size : Nat
  qs : List Nat

def review (N c : Nat) (b : Lot) : Nat → List Nat → Bool
  | _,[] => true
  | top,q::qs =>
    Nat.blt q top && Nat.ble b.lower q && Nat.ble (2^b.power) q &&
    Nat.blt (2*b.stop) q && Nat.blt (N%q+1) b.start && good c q &&
    review N c b q qs

def approved (N c bot : Nat) : Nat → List Lot → Bool
  | top,[] => Nat.ble bot top
  | top,b::bs =>
    Nat.ble b.lower top && (b.qs.length==b.size) &&
    review N c b top b.qs && approved N c bot b.lower bs

def score (lo hi : Nat) : List Lot → Nat
  | [] => 0
  | b::bs => (if Nat.ble b.start lo && Nat.ble hi b.stop then b.power*b.size else 0)
    + score lo hi bs

abbrev Band := Nat × Nat
def margin (count bits pos : Nat) :=
  Nat.blt (26240+4*bits*pos) (509*pos+384*count)

def passes (N : Nat) (qs : List Lot) : Nat → List Band → Bool
  | lo,[] => Nat.blt (26240+128*(N+1)) (509*lo)
  | lo,(hi,bits)::xs =>
    let m := score lo hi qs
    Nat.ble ((4*(N+1))^32) (lo^32*2^bits) &&
    margin m bits lo && margin m bits hi &&
    passes N qs (hi+1) xs

theorem approvedJoin {N c top mid bot : Nat} {l r : List Lot}
    (a : approved N c mid top l=true) (b : approved N c bot mid r=true) :
    approved N c bot top (l++r)=true := by
  have grow {x y : Nat} (u : x≤y) (z : approved N c bot x r=true) :
      approved N c bot y r=true := by
    cases r with
    | nil =>
      simp only [approved,Nat.ble_eq] at z ⊢;omega
    | cons d ds =>
      simp only [approved,Bool.and_eq_true,Nat.ble_eq] at z ⊢
      refine ⟨⟨⟨by omega,z.1.1.2⟩,?_⟩,z.2⟩
      have v := z.1.2
      cases e : d.qs with
      | nil => rfl
      | cons q qs =>
        rw [e] at v
        simp only [review,Bool.and_eq_true,Nat.blt_eq] at v ⊢
        exact ⟨⟨⟨⟨⟨⟨by omega,v.1.1.1.1.1.2⟩,v.1.1.1.1.2⟩,v.1.1.1.2⟩,v.1.1.2⟩,v.1.2⟩,v.2⟩
  induction l generalizing top with
  | nil => rw [approved,Nat.ble_eq] at a;exact grow a b
  | cons x l ih =>
    rw [approved,Bool.and_eq_true] at a
    rw [List.cons_append,approved,Bool.and_eq_true]
    exact ⟨a.1,ih a.2⟩
end More67
