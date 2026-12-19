import Plus.TrapBranch
open Poly Peel Trap
namespace Link
set_option maxHeartbeats 2100000
variable {p m n i : Nat}
theorem oddGap {n v m : Int} (l : 0<n) (r : n≤2*m) (n4 : 4∣n) (odd : ¬2∣m)
    (x : -n-m<v) (y : v<n) (d : 3*m^2∣n^2-v^2) : v= -n := by
  have c := Int.mul_nonneg (show 0≤2*m-n by omega) (show 0≤2*m+n by omega)
  have u := Int.mul_pos (show 0<m by omega) (show 0<m by omega)
  have f := Int.mul_pos l l
  have t := Int.mul_pos (show 0<3*m-v by omega) (show 0<3*m+v by omega)
  have k : 0≤v*v := by rcases Int.le_total 0 v with e|e;exact Int.mul_nonneg e e;have := Int.mul_nonneg (show 0≤ -v by omega) (show 0≤ -v by omega);grind
  obtain ⟨j,e⟩ := d
  have i1 := Int.lt_of_mul_lt_mul_left (a:=3*m^2) (b:= -3) (c:=j) (by grind) (by grind)
  have i2 := Int.lt_of_mul_lt_mul_left (a:=3*m^2) (b:=j) (c:=2) (by grind) (by grind)
  have mo := (Zig.sq8 m).resolve_left (fun z => odd z.1)
  have no : n^2%8=0 := by
    obtain ⟨b,h⟩ := n4
    rw [show n^2=8*(2*b^2) by rw [h];grind];omega
  have st := Zig.sq8 v
  have g : j=0 := by
    rcases (show j= -2 ∨ j= -1 ∨ j=0 ∨ j=1 by omega) with z|z|z|z <;> rw [z] at e <;> omega
  rw [g] at e
  have j1 : n+v=0 := Int.eq_of_mul_eq_mul_left (show n-v≠0 by omega) (by grind)
  omega

theorem wideBound {p m n i v : Int} (a : 0<i) (b : i<n) (r : n≤2*m) (w : 3*m<p)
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

theorem wideBase (hp : IsPrime p) (lp : 11≤p) (sm : 3*m<p)
    (a : 0<i) (b : i<n) (r : n≤2*m) (n4 : 4∣n) (odd : ¬2∣m) (q : Int)
    (h : q^2=(3*(m:Int)^2+2*p*n)^2-24*p*i*m^2) : False := by
  obtain ⟨v,z⟩ := sign (d:=3*(m:Int)^2) (a:=3*(m:Int)^2*n+p*n^2-6*i*m^2)
    hp lp (show q^2-(3*(m:Int)^2)^2=_ by rw [h];grind)
  have P : 0<(p:Int) := by omega
  have e : (p:Int)*((n:Int)^2-v^2)=3*m^2*(v-n+2*i) :=
    Int.eq_of_mul_eq_mul_left (show 4*(p:Int)≠0 by omega) (by grind)
  have l : 0<(n:Int) := by omega
  have R : (n:Int)≤2*m := by omega
  have g := (primeUnit hp (by decide : 0<3) (by omega)).mul_right
    ((primeUnit hp (show 0<m by omega) (by omega)).pow_right 2)
  have d : 3*(m:Int)^2∣(n:Int)^2-v^2 := Zig.removeC (a:=p)
    (by simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast];exact g.symm)
    (by rw [e];exact Int.dvd_mul_right _ _)
  obtain ⟨u,t⟩ := wideBound (p:=p) (m:=m) (n:=n) (i:=i) (by omega) (by omega) R (by omega) e
  rw [oddGap l R (by omega) (by omega) u t d] at e
  have k := Int.mul_pos (show 0<(m:Int) by omega) (show 0<(m:Int) by omega)
  have y : -(n:Int)-n+2*i=0 :=
    Int.eq_of_mul_eq_mul_left (show 3*(m:Int)^2≠0 by grind) (by grind)
  omega

theorem wideCut {p m n i : Nat} {r z : Rat}
    (hp : IsPrime p) (lp : 11≤p) (sm : 3*m<p)
    (a : 0<i) (b : i<n) (u : n≤2*m) (n4 : 4∣n) (odd : ¬2∣m)
    (w : 2*p*m*r=3*(m:Rat)^2+2*p*n) (l : 0<z) (e : p*(r^2-z^2)=6*(i:Rat)) : False := by
  have v := Rat.natCast_pos.mpr (show 0<p by omega)
  have g := Rat.natCast_pos.mpr (show 0<m by omega)
  have t := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat)<2) v) g) l
  obtain ⟨q,H⟩ := positiveRoot t ((3*(m:Int)^2+2*p*n)^2-24*p*i*m^2) (by
    simp only [Rat.intCast_pow,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,
      Rat.intCast_ofNat,Rat.intCast_natCast,←w]
    have y := congrArg (fun x : Rat => 4*p*(m:Rat)^2*x) e
    dsimp only at y;grind)
  exact wideBase hp lp sm a b u n4 odd q H

#print axioms wideCut
end Link
