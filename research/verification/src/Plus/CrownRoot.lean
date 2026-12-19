import Plus.CrownSieve
namespace Count15
open Narrow Patch15 Strip
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false
variable {p : Nat} {k R W L x y w m A r i j z a b s t : Int} {ps qs ts : List Key}
variable {u v D C : Int}

theorem coprimePair (g : Root (Yeq D C i j)) :
    ∃u v : Int, 0<u ∧ u<v ∧ u.natAbs.Coprime v.natAbs ∧ Yeq D C i j u v := by
  obtain ⟨s,t,l,r,e⟩ := g
  let d := s.gcd t
  have d1 : 0<d := Int.gcd_pos_of_ne_zero_left t (by omega)
  have f : ((s.natAbs/d:Nat):Int)*d=s := by
    rw [←Int.natCast_mul,Nat.div_mul_cancel (show d∣s.natAbs from Nat.gcd_dvd_left s.natAbs t.natAbs)]
    exact Int.natAbs_of_nonneg (by omega)
  have h : ((t.natAbs/d:Nat):Int)*d=t := by
    rw [←Int.natCast_mul,Nat.div_mul_cancel (show d∣t.natAbs from Nat.gcd_dvd_right s.natAbs t.natAbs)]
    exact Int.natAbs_of_nonneg (by omega)
  refine ⟨((s.natAbs/d:Nat):Int),((t.natAbs/d:Nat):Int),?_,?_,?_,?_⟩
  · apply Int.lt_of_mul_lt_mul_right (a:=(d:Int)) <;> omega
  · exact Int.lt_of_mul_lt_mul_right (by rw [f,h];exact r) (by omega)
  · rw [Int.natAbs_natCast,Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd d1
  unfold Yeq at *
  apply Int.eq_of_mul_eq_mul_right (show (d:Int)^3≠0 from Int.ne_of_gt (Int.pow_pos (by omega)))
  grind

theorem gapCop (c : u.natAbs.Coprime v.natAbs) : v.natAbs.Coprime (v-u).natAbs := by
  let d := v.natAbs.gcd (v-u).natAbs
  have a : d∣v.natAbs := Nat.gcd_dvd_left _ _
  have b : (d:Int)∣v-u := Int.natAbs_dvd_natAbs.mp (Nat.gcd_dvd_right _ _)
  have t := Int.dvd_sub (show (d:Int)∣v from Int.natAbs_dvd_natAbs.mp a) b
  rw [show v-(v-u)=u by omega] at t
  have m := Nat.dvd_gcd (show d∣u.natAbs from Int.natAbs_dvd_natAbs.mpr t) a
  rw [c.gcd_eq_one] at m
  exact Nat.eq_one_of_dvd_one m

theorem dividesD (c : u.natAbs.Coprime v.natAbs) (e : Yeq D C i j u v) :
    v^2∣D := by
  apply Zig.removeC (a:=u^2*(v-u))
  · simp only [Int.natAbs_pow,Int.natAbs_mul]
    exact ((c.symm.pow_right 2).mul_right (gapCop c)).pow_left 2
  exact ⟨C*(j*v-(i+j)*u),by unfold Yeq at e;grind⟩
end Count15
