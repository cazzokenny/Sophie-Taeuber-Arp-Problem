import Plus.CrownRoot
namespace Count15
open Narrow Patch15 Strip
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false
variable {p : Nat} {k R W L x y w m A r i j z a b s t : Int} {ps qs ts : List Key}
variable {u v D : Int}

theorem numeratorUnit (h : Poly.IsPrime p) (g : u.natAbs.Coprime v.natAbs)
    (n : ¬(p:Int)∣b) (w : ¬(p:Int)∣j)
    (e : Yeq D (p*b^2) i j u v) : ¬(p:Int)∣u := by
  intro d
  have k : ¬(p:Int)∣v := by
    intro f
    have t : p∣u.natAbs.gcd v.natAbs :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr d) (Int.natAbs_dvd_natAbs.mpr f)
    rw [g.gcd_eq_one] at t
    have := Nat.le_of_dvd (by decide : 0<1) t
    have := h.1;omega
  have m : (p:Int)∣b^2*v^2*(j*v-(i+j)*u) := by
    obtain ⟨z,rfl⟩ := d
    have := h.1
    unfold Yeq at e
    exact ⟨D*z^2*(v-p*z),Int.eq_of_mul_eq_mul_left
        (show (p:Int)≠0 by omega) (by grind)⟩
  have r := Zig.remove h (prod h (Zig.noSq h n) (Zig.noSq h k)) m
  have t := Int.dvd_add r (Int.dvd_mul_of_dvd_right (b:=i+j) d)
  exact prod h w k (by simpa using t)

/-- A scale-free obstruction for any positive Y weights, with no
    assumption on further refinement. The fraction a/b need not be reduced. -/
theorem early (h : Poly.IsPrime p) (l : 24<(p:Int))
    (r : UnitPair p (a,b)) (n : 0<j) (j1 : j<p)
    (e : Root (Yeq (24*a^2) (p*b^2) i j)) :
    ∃u v : Int, 0<u ∧ u<v ∧ u.natAbs.Coprime v.natAbs ∧
      (p:Int)∣v-u ∧ v^2∣24*a^2 ∧ (p:Int)^2<24*a^2 := by
  obtain ⟨u,v,t,m,c,g⟩ := coprimePair e
  have b0 := numeratorUnit h c r.2.2.2 (interval n j1) g
  have z := prod h (interval (by decide) l) (Zig.noSq h r.2.2.1)
  have v0 : (p:Int)∣v-u := Zig.remove h (prod h z (Zig.noSq h b0))
    ⟨b^2*v^2*(j*v-(i+j)*u),by unfold Yeq at g;grind⟩
  have j := dividesD c g
  have k := Int.le_of_dvd (show 0<v-u by omega) v0
  have hh := Int.le_of_dvd (Int.mul_pos (show 0<24 by decide)
      (show 0<a^2 from Int.pow_pos r.1)) j
  have g1 := Int.mul_lt_mul_of_pos_left (show (p:Int)<v by omega) (show (0:Int)<p by omega)
  have g2 := Int.mul_lt_mul_of_pos_right (show (p:Int)<v by omega) (show 0<v by omega)
  exact ⟨u,v,t,m,c,v0,j,by grind⟩
end Count15
