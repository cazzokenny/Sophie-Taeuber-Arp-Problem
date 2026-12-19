import Plus.DoubleSigns
open Poly Contact
namespace Fork
set_option maxHeartbeats 1400000
variable {q : Nat} {h X L T v : Rat}
theorem integrable (p : IsPrime q) (b : soft q (v*(v+1-h))) (a : O q h) : O q v := by
  by_cases z : O q v
  · exact z
  exact (((cut p z b).add a).sub (oneO q)).change (by grind)

theorem third (p : IsPrime q) (l : soft q L) (w : soft q T)
    (a : soft q (v*(v+1-h))) (e : 2*T=4*h+4*h^2-h*(L+1+h^2)-2*v^2) : O q v := by
  apply integrable p a
  by_cases g : O q h
  · exact g
  have hi := inverse p g
  have t := Rat.mul_inv_cancel _ (nz g)
  have vi : O q (v*h⁻¹) := by
    by_cases z : O q v
    · exact z.mul hi
    exact ((((cut p z a).sub (oneO q)).mul hi).add (oneO q)).change (by grind)
  have q1 := (divide p g w).mul hi
  have q2 := divide p g l
  have q3 := vi.sq
  have eq : h=3*h⁻¹+4-L*h⁻¹-2*(v*h⁻¹)^2-2*(T*h⁻¹*h⁻¹) := by
    have u := congrArg (fun x : Rat => x*(h⁻¹)^2) e;dsimp only at u
    have f := congrArg (fun x : Rat => x^2) t;dsimp only at f
    grind
  rw [eq]
  exact (((((threeO q).mul hi).add (by simpa using integer q 4)).sub q2).sub
    ((twoO q).mul q3)).sub ((twoO q).mul q1)

theorem second (p : IsPrime q) (l : soft q (X^2-h^2)) (w : soft q T)
    (a : soft q (v*(v+1-h))) (e : T=4*h+2*h^2-2*h*X-v^2) : O q v := by
  by_cases z : O q v
  · exact z
  have y := cut p z a
  have g : ¬O q h := fun j => z (((y.add j).sub (oneO q)).change (by grind))
  exact False.elim (oneSign p g l
    (((((w.add a).add a).sub (mild y.sq)).add (mild (oneO q))).change (by grind)))

theorem first {r d b : Rat} (p : IsPrime q) (u : soft q (r^2+d^2-b^2))
    (v : soft q (r*d)) (w : soft q (b*(4-r))) : O q r := by
  by_cases h : O q r
  · exact h
  have a : O q d := cut p h v
  have l : ¬O q (4-r) := fun e => h (((by simpa using integer q 4 : O q 4).sub e).change (by grind))
  have c : O q b := cut p l (w.change (by grind))
  exact sq p (((u.sub (mild a.sq)).add (mild c.sq)).change (by grind))
end Fork
