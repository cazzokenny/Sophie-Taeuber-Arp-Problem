import Plus.WidthPowers
import Plus.WidthLarge
open Mixed Poly
namespace Drift
set_option maxHeartbeats 1800000
variable {m n p : Nat} {s t : V Rat} {u w : V Int}

def UnitLength (p : Nat) (x : Rat) :=
  ∃ a b : Int, ¬(p:Int)∣a ∧ ¬(p:Int)∣b ∧ x*(b:Rat)=(a:Rat)

theorem unitScaled (hp : IsPrime p) (lo : 0<m) (hi : m<p)
    (a : Clear m s u) (l : UnitLength p (L s)) : ¬(p:Int) ∣ L u := by
  obtain ⟨x,y,r,_,k⟩ := l
  have h : L u*y=m*x := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_natCast,a.len,Rat.mul_assoc,k]
  intro d;apply r
  apply Zig.removeC (a:=(m:Int)) (by simpa using Trap.primeUnit hp lo hi)
  rw [←h];exact Int.dvd_mul_of_dvd_left d

theorem tiny {x j : Int} {r : Rat} (e : (x:Rat)=(m:Rat)*n*r)
    (a : 0<m) (b : 0<n) (h : 0≤r) (d : j∣x)
    (k : (m:Rat)*n*r<(j:Rat)) : r=0 := by
  rw [←e] at k
  have f := Rat.intCast_lt_intCast.mp k
  have l := Rat.mul_pos (Rat.natCast_pos.mpr a) (Rat.natCast_pos.mpr b)
  have g : 0≤x := Rat.intCast_nonneg.mp (by rw [e];exact Rat.mul_nonneg (Rat.le_of_lt l) h)
  have y := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
  rw [y] at e
  by_cases z : r=0
  · exact z
  have := Rat.mul_pos l (show 0<r by grind)
  simp at e;grind

theorem localTest (hp : IsPrime p) (a : Clear m s u) (b : Clear n t w)
    (va : valid s) (vb : valid t) (e : Q s=3*(p:Rat)) (f : Q t=3*(p:Rat))
    (h : L s=L t) (l : 0<L s) (lo : 0<m) (no : 0<n)
    (r : Multiple p u w) (bot : 0≤distance s t) (top : distance s t≤60*(p:Rat))
    (small : 144*(Nat.gcd m n)^2*(m*n)<p ∨ (60*(m*n)<p ∧ UnitLength p (L s))) :
    distance s t=0 := by
  have G := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left m n) lo
  have J := Nat.mul_pos lo no
  have R := Nat.mul_le_mul_right (m*n) (show 60≤144*(Nat.gcd m n)^2 by
    have := Nat.pow_pos (n:=2) G;omega)
  have H : 60*(m*n)<p := by rcases small with z|z <;> omega
  have A : m*n<p := by omega
  have B : m<p := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right m no) A
  have C := Rat.natCast_pos.mpr (show 0<p by omega)
  have F := Rat.mul_pos (Rat.natCast_pos.mpr lo) (Rat.natCast_pos.mpr no)
  have k := costInt a b e f
  by_cases d : (p:Int)∣L u
  · have j : 144*(Nat.gcd m n)^2*(m*n)<p := by
      rcases small with z|z
      · exact z
      exact False.elim (unitScaled hp lo B a z.2 d)
    have y := lowerLength hp lo B l a b h d
    have W := large va vb e f y h C (Rat.natCast_pos.mpr G)
    apply tiny k lo no bot (firstPower (a.area e) r)
    have v := Rat.mul_le_mul_of_nonneg_left W (Rat.le_of_lt F)
    have z := Rat.natCast_lt_natCast.mpr j
    simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat] at z
    rw [Rat.intCast_natCast];grind
  apply tiny k lo no bot (secondPower hp J A (a.area e) (b.area f) (sameLength a b h) d r)
  have v := Rat.mul_le_mul_of_nonneg_left top (Rat.le_of_lt F)
  have z := Rat.natCast_lt_natCast.mpr H
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at z
  have := Rat.mul_lt_mul_of_pos_left z C
  rw [Rat.intCast_pow,Rat.intCast_natCast];grind
#print axioms localTest
end Drift
