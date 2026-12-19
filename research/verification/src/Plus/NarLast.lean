import Plus.NarThree
open Poly
namespace Narrow
set_option maxHeartbeats 2400000
variable {p : Nat} {n i j k X : Int}

theorem finalCase (hp : IsPrime p) (lp : 11≤p) (u : 0<n) (w : n<p) (m : 3*k<n)
    (l : 0<i) (r : 0<j) (a : 2*n^2<3*X) (b : X=p*(9*j))
    (f : (3*X-2*n^2)*(12*p*k+2*n^2-X-2*n^2)=72*i*p*n^2) : False := by
  have v := Int.mul_pos u u
  have t := Int.mul_pos l (show 0<n^2 by grind)
  have g : (27*p*j-2*n^2)*(4*k-3*j)=24*i*n^2 :=
    Int.eq_of_mul_eq_mul_left (show 3*(p:Int)≠0 by omega) (by rw [b] at f;grind)
  have d : (2:Int)∣j^2 := Zig.removeC (a:=p)
    (by rw [Int.natAbs_natCast];exact (Trap.primeUnit hp (show 0<(2:Int).natAbs by decide) (by omega)).symm)
    (show (2:Int)∣(p:Int)*j^2 from
      ⟨54*p*j*k-n^2*(4*k-3*j)-12*i*n^2-40*p*j^2,by grind⟩)
  have d1 := Zig.sq8 j
  obtain ⟨z,o⟩ := (show 2∣j by omega)
  rw [o] at g b
  have E : (27*p*z-n^2)*(2*k-3*z)=6*i*n^2 := by grind
  have C : n^2∣27*z*(2*k-3*z) := Zig.removeC (unit hp u w)
    (show n^2∣(p:Int)*(27*z*(2*k-3*z)) from ⟨6*i+(2*k-3*z),by grind⟩)
  have Q : 0<2*k-3*z := by
    by_cases h : 2*k-3*z≤0
    · have y := Int.mul_le_mul_of_nonneg_left h (show 0≤27*p*z-n^2 by grind)
      grind
    omega
  have z1 := Int.le_of_dvd (Int.mul_pos (show 0<27*z by omega) Q) C
  have g1 := Int.mul_pos (show 0<n-3*k by omega) (show 0<n+3*k by omega)
  have t1 : 0≤(k-3*z)*(k-3*z) := by
    rcases Int.le_total 0 (k-3*z) with h|h
    · exact Int.mul_nonneg h h
    have := Int.mul_nonneg (show 0≤3*z-k by omega) (show 0≤3*z-k by omega);grind
  grind
end Narrow
