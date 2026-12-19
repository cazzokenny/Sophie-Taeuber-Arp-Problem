import Plus.TrapCongruence
open Poly
namespace Trap
set_option maxHeartbeats 1900000
variable {p : Nat} {M X Y j n i : Int}

theorem last (hp : IsPrime p) (lp : 11≤p) (l : 0<M) (w : 3*M<p)
    (N : n≤M) (I : 0<i) (x : 6*M^2<3*X) (r : 3*X+6*M^2<18*M^2)
    (g : (p:Int)∣X)
    (f : (3*X-6*M^2)*(4*p*n+6*M^2-X-6*M^2)=72*i*p*M^2) : False := by
  obtain ⟨L,h⟩ := g
  have P : 0<(p:Int) := by omega
  have e : (p*L-2*M^2)*(4*n-L)=24*i*M^2 :=
    Int.eq_of_mul_eq_mul_left (show 3*(p:Int)≠0 by omega) (by rw [h] at f;grind)
  have E : (2:Int)∣L^2 := Zig.removeC (a:=p) (by
    rw [Int.natAbs_natCast]
    exact (primeUnit hp (show 0<(2:Int).natAbs by decide) (by omega)).symm)
    (show (2:Int)∣(p:Int)*L^2 from ⟨2*p*L*n-M^2*(4*n-L)-12*i*M^2,by grind⟩)
  have t : (2:Int)∣L := by have := Zig.sq8 L;omega
  obtain ⟨a,z⟩ := t
  rw [z] at e h
  have R : (p*a-M^2)*(2*n-a)=6*i*M^2 := by grind
  have m0 := Int.mul_pos l l
  have m1 := Int.mul_lt_mul_of_pos_right w l
  have A : 0<a := Int.lt_of_mul_lt_mul_left (a:=p) (by grind) (by omega)
  have B : a<M := Int.lt_of_mul_lt_mul_left (a:=p) (by grind) (by omega)
  have D : M^2∣a*(2*n-a) := Zig.removeC (a:=p)
    (by rw [Int.natAbs_pow,Int.natAbs_natCast]
        exact ((primeUnit hp (show 0<M.natAbs by omega) (by omega)).pow_right 2).symm)
    (show M^2∣(p:Int)*(a*(2*n-a)) from ⟨6*i+(2*n-a),by grind⟩)
  have L1 : 0<2*n-a := by
    by_cases o : 2*n-a≤0
    · have b := Int.mul_le_mul_of_nonneg_left o (show 0≤(p:Int)*a-M^2 by grind)
      have := Int.mul_pos I m0
      grind
    omega
  have K := Int.le_of_dvd (Int.mul_pos A L1) D
  have S := Int.mul_pos (show 0<M-a by omega) (show 0<M-a by omega)
  have T := Int.mul_le_mul_of_nonneg_left N (show 0≤a by omega)
  grind
#print axioms last
end Trap
