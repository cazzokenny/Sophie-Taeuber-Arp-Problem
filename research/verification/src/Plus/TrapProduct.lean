import Plus.TrapRational
open Poly
namespace Trap
set_option maxHeartbeats 1800000
variable {p : Nat} {M A B j n i : Int}

theorem removeP (hp : IsPrime p) (lp : 11≤p) (l : 0<M) (w : 3*M<p) :
    (6*M^2).natAbs.Coprime (p:Int).natAbs := by
  have r : M.natAbs<p := by omega
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  exact ((primeUnit hp (show 0<(6:Int).natAbs by decide) (by omega)).mul_right
    ((primeUnit hp (show 0<M.natAbs by omega) r).pow_right 2)).symm

/-- This product argument works in either order. One factor is below 9M²,
    and so is the other. The complementary residue has distance < 6M². -/
theorem force (hp : IsPrime p) (lp : 11≤p) (l : 0<M) (w : 3*M<p)
    (a : 0<A) (x : A<9*M^2) (b : 0<B) (y : B<9*M^2)
    (e : A*B=18*j*p*M^2) (c : (p:Int)∣A) (d : (p:Int)∣B-6*M^2) : B=6*M^2 := by
  obtain ⟨L,h⟩ := c
  obtain ⟨Z,k⟩ := d
  have g : 0<(p:Int) := by omega
  have u := Int.mul_lt_mul_of_pos_right w l
  have v := Int.mul_pos l l
  have L0 : 0<L := Int.lt_of_mul_lt_mul_left (a:=p) (by grind) (by omega)
  have L1 : L<3*M := Int.lt_of_mul_lt_mul_left (a:=p) (by grind) (by omega)
  have Z0 : -2*M<Z := Int.lt_of_mul_lt_mul_left (a:=p) (by grind) (by omega)
  have Z1 : Z<2*M := Int.lt_of_mul_lt_mul_left (a:=p) (by grind) (by omega)
  have E : L*B=18*j*M^2 := Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by omega)
    (by rw [h] at e;grind)
  have D : 6*M^2∣L*Z := Zig.removeC (removeP hp lp l w)
    (show 6*M^2∣(p:Int)*(L*Z) from ⟨3*j-L,by rw [show B=6*M^2+p*Z by omega] at E;grind⟩)
  have a1 := Int.mul_lt_mul_of_pos_left Z1 L0
  have b1 := Int.mul_lt_mul_of_pos_left Z0 L0
  have c1 := Int.mul_lt_mul_of_pos_right L1 l
  have z1 : L*Z<6*M^2 := by grind
  have z2 : -(6*M^2)<L*Z := by grind
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs D (by omega)
  have : Z=0 := Int.eq_of_mul_eq_mul_left (show L≠0 by omega) (by grind)
  rw [this] at k;grind

theorem notBoth (hp : IsPrime p) (lp : 11≤p) (l : 0<M) (w : 3*M<p)
    (J : 0<j) (small : j<M) (e : A*B=18*j*p*M^2)
    (c : (p:Int)∣A) (d : (p:Int)∣B) : False := by
  obtain ⟨L,h⟩ := c
  obtain ⟨Z,k⟩ := d
  have f : (p:Int)∣6*M^2*(3*j) :=
    ⟨L*Z,Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by omega) (by rw [h,k] at e;grind)⟩
  have g := Zig.removeC (removeP hp lp l w).symm f
  have := Int.le_of_dvd (show 0<3*j by omega) g
  omega
#print axioms force
end Trap
