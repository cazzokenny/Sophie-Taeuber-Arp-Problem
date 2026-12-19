import Plus.More67Result
namespace More67.Scale
open Narrow Poly
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {t k S U q a b x y z n : Nat} {d : Row}

/-- The part of S available before a first counted cut. -/
def usable (k S : Nat) := Nat.gcd S (fac (k-1))
def budget (k S : Nat) := k * usable k S
def side (k S : Nat) := 4 * prime * k * S
def threshold : Nat := 2879754264695600474040784576

/-- A divisor remains large even when all powers of a chosen prime are removed. -/
def Spread (U : Nat) : Prop :=
  ∀q, IsPrime q → ∃r, r∣U ∧ 3000000000000<r^2 ∧ ¬q∣r

def TwoPrimes (k S : Nat) : Prop :=
  ∃p q, IsPrime p ∧ IsPrime q ∧ p<k ∧ q<k ∧ p∣S ∧ q∣S ∧ p≠q

def Restriction (k S : Nat) : Prop :=
  6000000000000 < budget k S ∧ Spread (budget k S) ∧
    threshold ≤ side k S ∧ TwoPrimes k S

theorem rowLimits (h : d∈rows) : 1≤d.k.toNat ∧ d.k.toNat≤1692338 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem facPrime (p : IsPrime q) (h : q∣fac n) : q≤n := by
  induction n with
  | zero =>
    have := Nat.eq_one_of_dvd_one h
    have := p.1;omega
  | succ n ih =>
    rw [fac] at h
    rcases splitPrime p h with u|u
    · exact Nat.le.step (ih u)
    exact Nat.le_of_dvd (by omega) u

theorem otherPrime (pos : 0<k) (cap : k≤1692338) (g : Spread (budget k S))
    (p : IsPrime q) :
    ∃r, IsPrime r ∧ r<k ∧ r∣S ∧ r≠q := by
  obtain ⟨r,h,w,u⟩ := g q p
  have big : k<r := by
    by_cases b : r≤1692338
    · have := Nat.pow_le_pow_left b 2;omega
    omega
  obtain ⟨a,b,i,j,e⟩ := Nat.dvd_mul.mp h
  have m := Nat.le_of_dvd pos i
  have v : 1<b := by
    by_cases t : b≤1
    · have := Nat.mul_le_mul_left a t;omega
    omega
  obtain ⟨z,f,nz⟩ := Thin.factor b v
  have c := Nat.dvd_trans nz j
  have s := Nat.dvd_trans c (Nat.gcd_dvd_left S (fac (k-1)))
  have t := facPrime f (Nat.dvd_trans c (Nat.gcd_dvd_right S (fac (k-1))))
  refine ⟨z,f,by omega,s,?_⟩
  rintro rfl
  rw [←e] at u
  exact u (Nat.dvd_mul_left_of_dvd nz a)

theorem two (pos : 0<k) (cap : k≤1692338) (g : Spread (budget k S)) : TwoPrimes k S := by
  obtain ⟨p,hp,r,v,_⟩ := otherPrime pos cap g pTwo
  obtain ⟨q,hq,s,w,u⟩ := otherPrime pos cap g hp
  exact ⟨p,q,hp,hq,r,s,v,w,Ne.symm u⟩

theorem minimum (h : d∈rows) (s : 0<S) (g : 6000000000000 < budget d.k.toNat S) :
    threshold ≤ side d.k.toNat S := by
  have v := Nat.mul_le_mul_left d.k.toNat (Nat.le_of_dvd s (Nat.gcd_dvd_left S (fac (d.k.toNat-1))))
  have z := Nat.lt_of_lt_of_le g v
  clear v g
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [side,prime,threshold] at * <;> omega

theorem conclude (h : d∈rows) (s : 0<S) (div : U∣budget d.k.toNat S)
    (u : 6000000000000<U) (g : Spread U) : Restriction d.k.toNat S := by
  have pos := (rowLimits h).1
  have m : 0<budget d.k.toNat S := Nat.mul_pos pos (Nat.gcd_pos_of_pos_right _ (facPos _))
  have t := Nat.lt_of_lt_of_le u (Nat.le_of_dvd m div)
  have w : Spread (budget d.k.toNat S) := by
    intro q p
    obtain ⟨r,l,b,n⟩ := g q p
    exact ⟨r,Nat.dvd_trans l div,b,n⟩
  exact ⟨t,w,minimum h s t,two pos (rowLimits h).2 w⟩

theorem noPrimePower (h : TwoPrimes k S) (p : IsPrime q) : ¬S∣q^n := by
  intro g
  have one {r : Nat} (f : IsPrime r) (w : r∣S) : r=q := by
    have t := Nat.dvd_trans w g
    by_cases y : r∣q
    · have a := Nat.le_of_dvd (by have := p.1;omega) y
      have b := f.1
      by_cases z : r<q
      · exact False.elim (p.2 r b z (Nat.mod_eq_zero_of_dvd y))
      omega
    have m := ((Junction.cop f y).pow_right n).eq_one_of_dvd t
    have := f.1;omega
  obtain ⟨a,b,f,j,_,_,i,l,w⟩ := h
  exact w ((one f i).trans (one j l).symm)
end More67.Scale
