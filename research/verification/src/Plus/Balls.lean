import Plus.Residues
open Poly Peel Contact
namespace Thin
set_option maxHeartbeats 1400000
def ball (q : Nat) (c x : Rat) := O q ((x-c)/q)
open Classical in
noncomputable def test (q : Nat) (c x : Rat) : Rat := if ball q c x then 1 else 0
variable {q : Nat} {x y z : Rat}

theorem ballSelf (q : Nat) (x : Rat) : ball q x x := by
  unfold ball;rw [Rat.div_def];exact (O.zero _).change (by grind)
theorem ballSymm (a : ball q x y) : ball q y x := by
  unfold ball at *;rw [Rat.div_def] at *
  exact a.neg.change (by grind)
theorem ballTrans (a : ball q x y) (b : ball q y z) : ball q x z := by
  unfold ball at *;rw [Rat.div_def] at *
  exact (a.add b).change (by grind)
theorem ballO (hp : IsPrime q) (u : ball q x y) : O q (y-x) := by
  have p := Rat.natCast_pos.mpr (show 0<q by have := hp.1;omega)
  exact (O.mul u (O.natural _ q)).change (Rat.div_mul_cancel (by grind))

theorem separate (hp : IsPrime q) : ¬ball q 0 1 := by
  intro z
  have p := Rat.natCast_pos.mpr (show 0<q by have := hp.1;omega)
  have w : (q:Rat)*((1-0)/q)=((1:Nat):Rat) := by rw [Rat.mul_comm,Rat.div_mul_cancel (by grind)];grind
  have h := O.divides z w (show q^1∣q by simp)
  simp at h
  have := hp.1;omega

theorem reciprocal (hp : IsPrime q) (bad : ¬ O q (x⁻¹)) : O q (x/q) := by
  let a := x⁻¹
  have u : q∣a.den := by
    by_cases z : q∣a.den
    · exact z
    exact False.elim (bad ⟨a.den,a.den_pos,Junction.cop hp z,_,O.reduced a⟩)
  have g : q.Coprime a.num.natAbs := by
    apply Junction.cop hp
    intro e
    have d := Nat.dvd_gcd e u
    rw [a.reduced] at d
    have := Nat.le_of_dvd (by decide : 0<1) d;have := hp.1;omega
  have v : 0<a.num.natAbs := by
    by_cases b : a.num.natAbs=0
    · rw [b,Nat.coprime_iff_gcd_eq_one,Nat.gcd_zero_right] at g;have := hp.1;omega
    omega
  obtain ⟨t,e⟩ := u
  have h := O.reduced a
  rw [e,Rat.natCast_mul] at h
  have xp : x≠0 := by
    intro z
    apply bad
    rw [z];exact (O.zero q).change (by rw [Rat.inv_zero])
  have k : x*a=1 := Rat.mul_inv_cancel _ xp
  have p := Rat.natCast_pos.mpr (show 0<q by have := hp.1;omega)
  have f : x/q*a.num=t := by
    apply canc p
    rw [←h,Rat.div_def]
    have := Rat.inv_mul_cancel q (by grind)
    calc
      _ = (x*a)*((q:Rat)⁻¹*q)*(t*q) := by grind
      _ = _ := by rw [k,this];grind
  refine ⟨a.num.natAbs,v,g,?_⟩
  by_cases l : 0≤a.num
  · exact ⟨t,by rw [←Rat.intCast_natCast a.num.natAbs,Int.natAbs_of_nonneg l,Rat.intCast_natCast,f]⟩
  exact ⟨-(t:Int),by rw [←Rat.intCast_natCast a.num.natAbs,show (a.num.natAbs:Int)= -a.num by omega,
    Rat.intCast_neg,Rat.intCast_neg,Rat.intCast_natCast];grind⟩

theorem allowed (hp : IsPrime q) (a x y : Rat) (w : Nat) :
    O q ((w:Rat)/(y-x)*(test q a y-test q a x)) := by
  by_cases h : O q ((y-x)⁻¹)
  · have f (t : Rat) : O q (test q a t) := by
      rw [test];split
      · simpa using O.natural q 1
      exact O.zero _
    rw [Rat.div_def]
    exact ((O.natural q w).mul h).mul ((f y).sub (f x))
  have t : ball q x y := reciprocal hp h
  have e : ball q a y ↔ ball q a x :=
    ⟨fun k => ballTrans k (ballSymm t),fun k => ballTrans k t⟩
  exact (O.zero q).change (by simp only [test,e];grind)
#print axioms allowed
end Thin
