import Plus.WidthInteger
open Mixed Poly
namespace Drift
set_option maxHeartbeats 1600000
variable {m n p : Nat} {s t : V Rat} {u w : V Int}

theorem sameLength (a : Clear m s u) (b : Clear n t w) (l : L s=L t) :
    (n:Int)*L u=(m:Int)*L w := by
  apply Rat.intCast_inj.mp
  rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_natCast,a.len,b.len,l]
  grind

theorem secondPower (hp : IsPrime p) (lo : 0<m*n) (hi : m*n<p)
    (a : Q u=3*(p:Int)*m^2) (b : Q w=3*(p:Int)*n^2)
    (l : (n:Int)*L u=(m:Int)*L w) (unit : ¬(p:Int)∣L u) (r : Multiple p u w) :
    (p:Int)^2∣value m n p u w := by
  have f := (Trap.primeUnit hp lo hi).pow_left 2
  apply Zig.removeC (a:=(m:Int)*n) (by
    rw [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact f)
  rw [differenceCost a b]
  obtain ⟨k,R,x,y,z,v⟩ := r
  have d : (p:Int) ∣ L u*(n-(m:Int)*k) := by
    refine ⟨m*L R,?_⟩
    unfold L at l ⊢;rw [x,v] at l;grind
  obtain ⟨j,hj⟩ := Zig.remove hp unit d
  let T := subV (scaleV j u) (scaleV (m:Int) R)
  have g : subV (scaleV (n:Int) u) (scaleV (m:Int) w)=scaleV (p:Int) T := by
    have e : (n:Int)=p*j+m*k := by omega
    simp only [subV,scaleV,T,x,y,z,v,e,V.mk.injEq];grind
  refine ⟨-Q T,?_⟩
  rw [g];simp only [Q,scaleV];grind

theorem lowerLength (hp : IsPrime p) (lo : 0<m) (hi : m<p) (pos : 0<L s)
    (a : Clear m s u) (b : Clear n t w) (l : L s=L t) (bad : (p:Int)∣L u) :
    (p:Rat)≤(Nat.gcd m n:Rat)*L s := by
  have e := sameLength a b l
  have d : (p:Int) ∣ L w := by
    apply Zig.removeC (a:=(m:Int)) (by simpa using Trap.primeUnit hp lo hi)
    rw [←e];exact Int.dvd_mul_of_dvd_right bad
  obtain ⟨i,h⟩ := bad;obtain ⟨j,k⟩ := d
  obtain ⟨z,u1⟩ := clearGcd (p:=p) (m:=m) (n:=n) (x:=L s) (i:=i) (j:=j)
    (by rw [←a.len,h,Rat.intCast_mul,Rat.intCast_natCast])
    (by rw [l,←b.len,k,Rat.intCast_mul,Rat.intCast_natCast])
  have g := Rat.natCast_pos.mpr (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left m n) lo)
  have pp := Rat.natCast_pos.mpr (show 0<p by omega)
  have zh : 0<(z:Rat) := by
    have := Rat.mul_pos g pos
    by_cases hz : 0<(z:Rat)
    · exact hz
    have := Rat.mul_le_mul_of_nonneg_left (show (z:Rat)≤0 by grind) (Rat.le_of_lt pp);grind
  have q : (1:Rat)≤z := by
    have s : 0<z := Rat.intCast_lt_intCast.mp (by simpa using zh)
    simpa using Rat.intCast_le_intCast.mpr (show 1≤z by omega)
  rw [u1];simpa using Rat.mul_le_mul_of_nonneg_left q (Rat.le_of_lt pp)
#print axioms secondPower
#print axioms lowerLength
end Drift
