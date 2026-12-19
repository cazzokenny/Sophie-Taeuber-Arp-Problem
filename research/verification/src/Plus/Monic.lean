import Plus.Junction
open Poly Peel
namespace Junction
set_option maxHeartbeats 1200000

theorem cop {p n : Nat} (hp : IsPrime p) (nd : ¬p∣n) : p.Coprime n := by
  have d := Nat.gcd_dvd_left p n
  have h := hp.1
  have u := Nat.pos_of_dvd_of_pos d (by omega : 0<p)
  have v := Nat.le_of_dvd (by omega : 0<p) d
  have w := Nat.gcd_dvd_right p n
  rw [Nat.coprime_iff_gcd_eq_one]
  by_cases g : p.gcd n = p
  · exact False.elim (nd (g ▸ w))
  by_cases a : p.gcd n = 1
  · exact a
  exact False.elim (hp.2 _ (by omega) (by omega) (Nat.dvd_iff_mod_eq_zero.mp d))

theorem nondiv {p n : Nat} (a : 0<n) (b : n<p) : ¬p∣n :=
  fun d => Nat.not_le.mpr b (Nat.le_of_dvd a d)

/-- A monic cubic with the last two coefficients divisible by p. -/
theorem monic {x : Rat} {p : Nat} (hp : IsPrime p) (hx : 0<x)
    (A B C : Int) (e : x^2*(x-A)=p*(B*x+C)) :
    ∃ l : Nat, x=l ∧ (p∣l ∨ (p:Int) ∣ A-l) := by
  obtain ⟨a,b,z,g,r⟩ := reduced (Rat.le_of_lt hx)
  have u : (b:Int) ∣ (a:Int)^3 := by
    refine ⟨(a:Int)^2*A+p*(B*a+C*b)*b,?_⟩
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_add,Rat.intCast_natCast,←r]
    have f := congrArg (fun t : Rat => t*(b:Rat)^3) e;dsimp only at f;grind
  have v := Int.natAbs_dvd_natAbs.mpr u
  simp only [Int.natAbs_pow,Int.natAbs_natCast] at v
  have t := (g.symm.pow_right 3).dvd_of_dvd_mul_right (by simpa using v : b∣1*a^3)
  rw [Nat.eq_one_of_dvd_one t] at r
  simp at r
  refine ⟨a,r,?_⟩
  by_cases d : p∣a
  · exact .inl d
  right
  have w : (p:Int) ∣ (A-a)*(a:Int)^2 := by
    refine ⟨-(B*a+C),?_⟩
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_add,Rat.intCast_sub,
      Rat.intCast_neg,Rat.intCast_natCast,←r];grind
  have m := Int.natAbs_dvd_natAbs.mpr w
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at m
  apply Int.natAbs_dvd_natAbs.mp
  simpa using ((cop hp d).pow_right 2).dvd_of_dvd_mul_right m

theorem smallX {p y j : Nat} (hp : IsPrime p) (gy : ¬p∣y) (n3 : ¬3∣y) (py : 0<y)
    {x : Rat} (lo : 0<x) (hi : x<1) (e : y*x=3*j) (a : Int)
    (m : 6*p*x=(a:Rat)) : False := by
  have w : (y:Int) ∣ 2*(j:Int)*(3*3*(p:Int)) := by
    refine ⟨a,?_⟩
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,←m]
    have t := congrArg (fun z : Rat => z*(6*p)) e;dsimp only at t;grind
  have g : IsPrime 3 := by constructor;decide;intro a h k;rw [show a=2 by omega];decide
  have gg := (cop g n3).symm
  have v := Int.natAbs_dvd_natAbs.mpr w
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at v
  have d : y ∣ 2*j := ((gg.mul_right gg).mul_right (cop hp gy).symm).dvd_of_dvd_mul_right v
  have u := Rat.mul_pos (Rat.natCast_pos.mpr py) lo
  have l := Rat.mul_lt_mul_of_pos_left hi (Rat.natCast_pos.mpr py)
  have z : 0<j := by
    by_cases z : j=0
    · rw [z] at e;simp at e;grind
    omega
  have r := Rat.natCast_le_natCast.mpr (Nat.le_of_dvd (by omega : 0<2*j) d)
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at r;grind
end Junction
