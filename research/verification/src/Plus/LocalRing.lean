import Plus.Monic
open Poly Peel
namespace Contact
set_option maxHeartbeats 1600000
/-- Rationals with a denominator coprime to the indicated number. -/
def O (n : Nat) (x : Rat) := ∃ d : Nat, 0<d ∧ n.Coprime d ∧ ∃ a : Int, x*d=a
variable {n : Nat} {x y : Rat}
theorem O.integer (n : Nat) (a : Int) : O n a := ⟨1,by decide,by simp,a,by simp⟩
theorem O.natural (n a : Nat) : O n a := by simpa using O.integer n a
theorem O.zero (n : Nat) : O n 0 := by simpa using O.integer n 0
theorem O.neg (p : O n x) : O n (-x) := by
  obtain ⟨d,l,g,a,t⟩ := p
  exact ⟨d,l,g,-a,by rw [Rat.intCast_neg,←t];grind⟩
theorem O.add (p : O n x) (q : O n y) : O n (x+y) := by
  obtain ⟨d,l,g,a,t⟩ := p
  obtain ⟨e,r,k,b,u⟩ := q
  refine ⟨d*e,Nat.mul_pos l r,g.mul_right k,a*e+b*d,?_⟩
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast,Rat.natCast_mul,←t,←u];grind
theorem O.sub (p : O n x) (q : O n y) : O n (x-y) := by
  rw [show x-y=x+ -y by grind];exact p.add q.neg
theorem O.mul (p : O n x) (q : O n y) : O n (x*y) := by
  obtain ⟨d,l,g,a,t⟩ := p
  obtain ⟨e,r,k,b,u⟩ := q
  refine ⟨d*e,Nat.mul_pos l r,g.mul_right k,a*b,?_⟩
  rw [Rat.intCast_mul,Rat.natCast_mul,←t,←u];grind
theorem O.sq (p : O n x) : O n (x^2) := by rw [show x^2=x*x by grind];exact p.mul p
theorem O.change (p : O n x) (e : x=y) : O n y := e ▸ p
theorem O.shift (h : O n (y-x)) : O n x ↔ O n y :=
  ⟨fun e => (e.add h).change (by grind),fun e => (e.sub h).change (by grind)⟩

theorem O.divides {k a : Nat} (h : O n x) (e : k*x=(a:Rat)) {m : Nat}
    (d : n^m∣k) : n^m∣a := by
  obtain ⟨b,l,g,t,v⟩ := h
  have u : (k:Int)∣(b:Int)*a := by
    refine ⟨t,?_⟩
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_natCast,←e,←v];grind
  have z := Int.natAbs_dvd_natAbs.mpr u
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at z
  exact (g.pow_left m).dvd_of_dvd_mul_left (Nat.dvd_trans d z)

theorem O.reduced (x : Rat) : x*x.den=(x.num:Rat) := by
  have h := x.num_divInt_den
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at h
  have e := congrArg (fun t : Rat => t*x.den) h
  dsimp only at e
  rw [Rat.div_mul_cancel (by have := Rat.natCast_pos.mpr x.den_pos;grind)] at e
  exact e.symm

theorem O.cancel (hp : IsPrime n) (bad : ¬O n x) (p : O n (x*y)) : O n y := by
  have u : n∣x.den := by
    by_cases z : n∣x.den
    · exact z
    exact False.elim (bad ⟨x.den,x.den_pos,Junction.cop hp z,_,O.reduced x⟩)
  have g : n.Coprime x.num.natAbs := by
    apply Junction.cop hp
    intro e
    have d := Nat.dvd_gcd e u
    rw [x.reduced] at d
    have := Nat.le_of_dvd (by decide : 0<1) d
    have := hp.1;omega
  obtain ⟨b,l,r,a,t⟩ := p
  have f : y*x.num*b=a*x.den := by
    rw [←O.reduced,←t];grind
  have z : 0<x.num.natAbs := by
    by_cases w : x.num.natAbs=0
    · rw [w,Nat.coprime_iff_gcd_eq_one,Nat.gcd_zero_right] at g;have := hp.1;omega
    omega
  refine ⟨x.num.natAbs*b,Nat.mul_pos z l,g.mul_right r,?_⟩
  by_cases v : 0≤x.num
  · refine ⟨a*x.den,?_⟩
    rw [Rat.intCast_mul,Rat.natCast_mul,←Rat.intCast_natCast,Int.natAbs_of_nonneg v,
      Rat.intCast_natCast];grind
  · refine ⟨-(a*x.den),?_⟩
    rw [Rat.intCast_neg,Rat.intCast_mul,Rat.natCast_mul,←Rat.intCast_natCast,
      show (x.num.natAbs:Int) = -x.num by omega,Rat.intCast_neg,Rat.intCast_natCast];grind
end Contact
