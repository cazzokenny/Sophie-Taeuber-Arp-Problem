import Plus.TrapBase
open Poly Contact Fork Peel
namespace Trap
set_option maxHeartbeats 1700000

theorem positiveRoot {x : Rat} (l : 0<x) (a : Int) (e : x^2=a) : ∃ u : Int, u^2=a := by
  obtain ⟨n,r⟩ := Thin.whole l (fun q p => sq p (mild ((O.integer q a).change e.symm)))
  exact ⟨n,Rat.intCast_inj.mp (by rw [Rat.intCast_pow,Rat.intCast_natCast,←r,e])⟩

/-- r is the long base and z the width at the proposed cut. -/
theorem baseCut {p m n i : Nat} {r z : Rat}
    (hp : IsPrime p) (lp : 11≤p) (sm : 3*m<p)
    (a : 0<i) (b : i<n) (u : n≤m)
    (w : 2*p*m*r=3*(m:Rat)^2+2*p*n) (l : 0<z) (e : p*(r^2-z^2)=6*(i:Rat)) : False := by
  have v := Rat.natCast_pos.mpr (show 0<p by omega)
  have g := Rat.natCast_pos.mpr (show 0<m by omega)
  have t := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat)<2) v) g) l
  obtain ⟨q,H⟩ := positiveRoot t ((3*(m:Int)^2+2*p*n)^2-24*p*i*m^2) (by
    simp only [Rat.intCast_pow,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,
      Rat.intCast_ofNat,Rat.intCast_natCast,←w]
    have y := congrArg (fun x : Rat => 4*p*(m:Rat)^2*x) e
    dsimp only at y;grind)
  exact base hp lp sm a b u q H

/-- X = V+U and Y = V-U. The product is integral. Use the second product
    directly at every prime, avoiding a quartic root argument. -/
theorem localPair {X Y C : Rat} {q : Nat} (p : IsPrime q)
    (c : O q C) (e : O q (X*Y)) (a : O q ((X-Y)*(2*C-X-3*Y))) : O q X ∧ O q (3*Y) := by
  have t := (twoO q).mul c
  have w : O q X := by
    by_cases n : O q X
    · exact n
    have v := cut p n (mild e)
    have u : ¬O q (X-Y) := fun b => n ((b.add v).change (by grind))
    have f := cut p u (mild a)
    exact ((t.sub f).sub ((threeO q).mul v)).change (by grind)
  refine ⟨w,?_⟩
  by_cases n : O q (X-Y)
  · exact (threeO q).mul ((w.sub n).change (by grind))
  have b := cut p n (mild a)
  exact ((t.sub w).sub b).change (by grind)
#print axioms baseCut
#print axioms localPair
end Trap
