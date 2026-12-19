import Plus.RowScale
open Poly Shapes10
namespace Rows35
set_option maxHeartbeats 1500000
def den (p D : Nat) := if D=0 then 1 else p
def target (p M D u : Nat) := (Q p M D+2*p*u^2)/den p D
def divisors (n : Nat) := (List.range (n+1)).filter (fun r => decide (r∣n))
def V : Nat → Nat
  | 0 => 0
  | n+1 => max (V n) (divisors (n+1)).length

variable {p M e D u r n j : Nat} {x : Piece}

theorem cap (pos : 0<j) (h : j≤n) : (divisors j).length≤V n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [V]
    by_cases b : j=n+1
    · rw [b];omega
    have := ih (by omega);omega

theorem denominator (p M D u : Nat) :
    den p D*target p M D u=Q p M D+2*p*u^2 ∧ den p D*H p M D=2*Q p M D := by
  have d : den p D∣Q p M D+2*p*u^2 := by
    cases D with
    | zero => simp [den]
    | succ i =>
      rw [show den p (i+1)=p from if_neg (by omega)]
      refine ⟨3*(p^i*M)^2*p+2*u^2,?_⟩
      unfold Q;rw [Nat.pow_succ];grind
  refine ⟨Nat.mul_div_cancel' d,?_⟩
  cases D with
  | zero => simp [den,H,Q];grind
  | succ i =>
    rw [show den p (i+1)=p from if_neg (by omega)]
    unfold H Q
    rw [show 2*(i+1)-1=i*2+1 by omega,Nat.pow_succ p (i*2),Nat.pow_mul,Nat.pow_succ p i]
    grind

theorem divisorTag (hp : IsPrime p) (f : Fits p (p^e*M) x)
    (h : Half p e D x u) (nd : ¬p∣r) (k : r∣x.lo) :
    0<target p M D u ∧ target p M D u≤H p M D ∧ r∣target p M D u := by
  obtain ⟨a,b⟩ := denominator p M D u
  have l := lowCut hp f h
  have pos : 0<target p M D u := by
    by_cases z : target p M D u=0
    · rw [z,Nat.mul_zero] at a;omega
    omega
  have high : target p M D u<H p M D :=
    Nat.lt_of_mul_lt_mul_left (show den p D*target p M D u<den p D*H p M D by rw [a,b];omega)
  have c := (Junction.cop hp nd).symm
  have w : r∣x.b*x.h := by rw [←(bounds f).2.2.2];exact Nat.dvd_mul_right_of_dvd k _
  have j : r∣p^(2*e)*(Q p M D+2*p*u^2) := by
    rw [←product f h]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd w _) _
  have t := (c.pow_right (2*e)).dvd_of_dvd_mul_left j
  rw [←a] at t
  refine ⟨pos,Nat.le_of_lt high,?_⟩
  by_cases g : D=0
  · simpa [den,g] using t
  rw [den,if_neg g] at t
  exact c.dvd_of_dvd_mul_left t

def Index (j r i : Nat) := ∃ h : i<(divisors j).length, (divisors j)[i]=r

theorem indexExists (l : 0<j) (h : j≤n) (k : r∣j) :
    ∃ i : Fin (V n), Index j r i.val := by
  have m : r∈divisors j :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd l k)),by simpa⟩
  obtain ⟨i,b,t⟩ := List.mem_iff_getElem.mp m
  exact ⟨⟨i,Nat.lt_of_lt_of_le b (cap l h)⟩,b,t⟩

theorem indexUnique {s i : Nat} (a : Index j r i) (b : Index j s i) : r=s := by
  obtain ⟨_,rfl⟩ := a
  obtain ⟨_,rfl⟩ := b
  rfl
end Rows35
