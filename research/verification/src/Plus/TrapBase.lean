import Plus.TrapSign
open Poly
namespace Trap
set_option maxHeartbeats 1600000
variable {p m n i : Nat}

theorem bound {p m n i v : Int} (a : 0<i) (b : i<n) (r : n≤m) (w : 3*m<p)
    (e : p*(n^2-v^2)=3*m^2*(v-n+2*i)) : -n-m<v ∧ v<n := by
  have l : 0<m := by omega
  have g := Int.mul_pos l l
  have s := Int.mul_pos a g
  have f : (n-v)*(3*m^2+p*(n+v))=6*i*m^2 := by grind
  have d := Int.mul_lt_mul_of_pos_right w l
  have P : 0<p := by omega
  have u : v<n := by
    by_cases t : n≤v
    · have z := Int.mul_pos P (show 0<n+v by omega)
      have j := Int.mul_nonneg (show 0≤v-n by omega) (show 0≤3*m^2+p*(n+v) by grind)
      grind
    omega
  refine ⟨?_,u⟩
  by_cases t : v≤ -n-m
  · have z := Int.mul_le_mul_of_nonneg_left (show n+v≤ -m by omega) (show 0≤p by omega)
    have j := Int.mul_nonneg (show 0≤n-v by omega) (show 0≤ -(3*m^2+p*(n+v)) by grind)
    grind
  omega

theorem base (hp : IsPrime p) (lp : 11≤p) (sm : 3*m<p)
    (a : 0<i) (b : i<n) (r : n≤m) (q : Int)
    (h : q^2=(3*(m:Int)^2+2*p*n)^2-24*p*i*m^2) : False := by
  obtain ⟨v,z⟩ := sign (d:=3*(m:Int)^2) (a:=3*(m:Int)^2*n+p*n^2-6*i*m^2)
    hp lp (show q^2-(3*(m:Int)^2)^2=_ by rw [h];grind)
  have P : 0<(p:Int) := by omega
  have e : (p:Int)*((n:Int)^2-v^2)=3*m^2*(v-n+2*i) :=
    Int.eq_of_mul_eq_mul_left (show 4*(p:Int)≠0 by omega) (by grind)
  have l : 0<(n:Int) := by omega
  have R : (n:Int)≤m := by omega
  have g := (primeUnit hp (by decide : 0<3) (by omega)).mul_right
    ((primeUnit hp (show 0<m by omega) (by omega)).pow_right 2)
  have d : 3*(m:Int)^2∣(n:Int)^2-v^2 := Zig.removeC (a:=p)
    (by simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast];exact g.symm)
    (by rw [e];exact Int.dvd_mul_right _ _)
  obtain ⟨u,t⟩ := bound (p:=p) (m:=m) (n:=n) (i:=i) (by omega) (by omega) R (by omega) e
  rw [gap l R u t d] at e
  have k := Int.mul_pos (show 0<(m:Int) by omega) (show 0<(m:Int) by omega)
  have y : -(n:Int)-n+2*i=0 :=
    Int.eq_of_mul_eq_mul_left (show 3*(m:Int)^2≠0 by grind) (by grind)
  omega
#print axioms base
end Trap
