import Plus.DoubleLocal
open Poly Contact
namespace Fork
set_option maxHeartbeats 1400000
variable {q : Nat} {h X Y : Rat}
theorem plusminus (p : IsPrime q) (d : soft q (X^2-h^2)) :
    O q (X+h) ∨ O q (X-h) := by
  by_cases r : O q (X+h)
  · exact .inl r
  exact .inr (cut p r (d.change (by grind)))

theorem negative (d : soft q (X^2-h^2)) (w : O q (X+h)) :
    soft q (h*(2*(X+h))) := ( (mild w.sq).sub d).change (by grind)
theorem positive (d : soft q (X^2-h^2)) (w : O q (X-h)) :
    soft q (h*(2*(X-h))) := (d.sub (mild w.sq)).change (by grind)

theorem forbid3 (p : IsPrime q) (u : ¬O q h) (f : soft q (h*(3*h+6))) : False := by
  by_cases v : q=3
  · have b := cut3 p u f v
    apply u
    apply (b.sub (twoO q)).change
    have := Rat.div_mul_cancel (a:=3*h+6) (show (3:Rat)≠0 by grind)
    grind
  have e := (cut p u f).sub (sixO q)
  have a : q.Coprime 3 := by
    apply Junction.cop p
    intro e
    have := Nat.le_of_dvd (by decide : 0<3) e
    have := p.1
    rw [show q=2 by omega] at e;exact (by decide : ¬2∣3) e
  have y : O q ((3:Rat)⁻¹) := ⟨3,by decide,a,1,by
    simp only [Rat.natCast_ofNat,Rat.intCast_ofNat];exact Rat.inv_mul_cancel 3 (by grind)⟩
  apply u
  apply (e.mul y).change
  have := Rat.inv_mul_cancel 3 (show (3:Rat)≠0 by grind);grind

theorem forbid1 (p : IsPrime q) (u : ¬O q h) (f : soft q (h*(-h+6))) : False :=
  u (((sixO q).sub (cut p u f)).change (by grind))

theorem oneSign (p : IsPrime q) (u : ¬O q h) (d : soft q (X^2-h^2))
    (e : soft q (h*(h+6-2*X))) : False := by
  rcases plusminus p d with f|f
  · exact forbid3 p u ((e.add (negative d f)).change (by grind))
  exact forbid1 p u ((e.add (positive d f)).change (by grind))

theorem twoSigns (p : IsPrime q) (d : soft q (X^2-h^2)) (w : soft q (Y^2-h^2))
    (e : soft q (h*(3*h+6-2*(X+Y)))) : O q (7*h) ∧ O q (X+h) ∧ O q (Y+h) := by
  by_cases u : O q h
  · exact ⟨(show O q 7 by simpa using integer q 7).mul u,
      (sq p ((d.add (mild u.sq)).change (by grind))).add u,
      (sq p ((w.add (mild u.sq)).change (by grind))).add u⟩
  rcases plusminus p d with f|f <;> rcases plusminus p w with g|g
  · have k : soft q (h*(7*h+6)) := ((e.add (negative d f)).add (negative w g)).change (by grind)
    exact ⟨((cut p u k).sub (sixO q)).change (by grind),f,g⟩
  · exact False.elim (forbid3 p u (((e.add (negative d f)).add (positive w g)).change (by grind)))
  · exact False.elim (forbid3 p u (((e.add (positive d f)).add (negative w g)).change (by grind)))
  · exact False.elim (forbid1 p u (((e.add (positive d f)).add (positive w g)).change (by grind)))
end Fork
