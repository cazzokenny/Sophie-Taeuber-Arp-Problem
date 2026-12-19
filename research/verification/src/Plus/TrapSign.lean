import Plus.BoxY
import Plus.ZigHeight
import Plus.ZigPrime
open Poly
namespace Trap
set_option maxHeartbeats 1500000
variable {p : Nat}
theorem sign (hp : IsPrime p) (lp : 11≤p) {d q a : Int}
    (h : q^2-d^2=4*p*a) : ∃ v : Int, q^2=(d+2*p*v)^2 := by
  have parity : 2∣q-d := by
    rw [show 4*(p:Int)*a=4*(p*a) by grind] at h
    have := Zig.sq8 q;have := Zig.sq8 d;omega
  have z : (p:Int)∣(q-d)*(q+d) := ⟨4*a,by grind⟩
  have two : ¬(p:Int)∣2 := by
    intro l
    have := Int.le_of_dvd (by decide : (0:Int)<2) l
    omega
  suffices ∀ u : Int, u^2=q^2 → 2∣u-d → (p:Int)∣u-d → ∃ v : Int, q^2=(d+2*p*v)^2 by
    by_cases n : (p:Int)∣q-d
    · exact this q rfl parity n
    have m := Zig.remove hp n z
    apply this (-q) (by grind) (by omega)
    rw [show -q-d= -(q+d) by grind]
    exact Int.dvd_neg.mpr m
  intro u e y b
  obtain ⟨t,f⟩ := y
  rw [f] at b
  obtain ⟨v,g⟩ := Zig.remove hp two b
  exact ⟨v,by rw [←e,show u=d+2*p*v by grind]⟩

theorem gap {n v m : Int} (l : 0<n) (r : n≤m) (x : -n-m<v) (y : v<n)
    (d : 3*m^2∣n^2-v^2) : v= -n := by
  have c := Int.mul_nonneg (show 0≤m-n by omega) (show 0≤m+n by omega)
  have u := Int.mul_pos (show 0<m by omega) (show 0<m by omega)
  have t := Int.mul_pos (show 0<n+m-v by omega) (show 0<n+m+v by omega)
  have f := Int.mul_nonneg (show 0≤m-n by omega) (show 0≤m by omega)
  have L : -(3*m^2)<n^2-v^2 := by grind
  have R : n^2-v^2<3*m^2 := by
    have sq : 0≤v*v := by rcases Int.le_total 0 v with e|e;exact Int.mul_nonneg e e;have := Int.mul_nonneg (show 0≤ -v by omega) (show 0≤ -v by omega);grind
    grind
  have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
  have k : n+v=0 := Int.eq_of_mul_eq_mul_left (show n-v≠0 by omega) (by grind)
  omega
#print axioms gap
end Trap
