import Plus.TridentLead
open Poly Contact Fork
namespace Trident
set_option maxHeartbeats 2400000
variable {p q : Nat} {X b C D : Rat}

theorem unit7 (h : IsPrime q) (v : q≠7) (a : O q (7*X)) : O q X := by
  have k : ¬q∣7 := by
    intro w
    have := Nat.le_of_dvd (by decide : 0<7) w
    have := h.1
    rcases (show q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 by omega) with e|e|e|e|e <;>
      rw [e] at w <;> revert w <;> decide
  exact unit h 7 k (by simpa using a)

/-- X is U+b. The two left areas differ from these two expressions
by integers, so no approximation to a pole is needed. -/
structure Second (q : Nat) (X b C : Rat) : Prop where
  A : Small q (X*(X+2-2*b))
  B : Small q (b^2-X^2-C^2+4*b+3)

theorem Second.large (a : Second q X b C) (h : IsPrime q) (x : ¬O q X) :
    O q (X+2-2*b) ∧ Small q (X^2-(2*b-2)^2) := by
  have v := a.A.cut h x
  exact ⟨v,nearSquare (a.A.change (by grind)) (v.change (by grind))⟩

theorem Second.regular (a : Second q X b C) (h : IsPrime q) (u : O q C) : O q X := by
  by_cases x : O q X
  · exact x
  obtain ⟨v,g⟩ := a.large h x
  have b0 : O q b := by
    apply tripleFactor h (a:= -4) (by simpa using (integer q 4).neg)
    apply ((((a.B.add g).add (small u.sq)).add (small (oneO q))).neg).base.change
    grind
  exact ((v.sub (twoO q)).add ((twoO q).mul b0)).change (by grind)

theorem Second.two (a : Second q X b C) (h : IsPrime q) (u : ¬O q C)
    (e : Small q (C*(2*b-2*C))) : O q X := by
  have r : O q (C-b) := by
    by_cases y : q=2
    · have z := reducePole h u (e.exactAt (.inl y))
      rw [show (q:Rat)=2 by rw [y,Rat.natCast_ofNat]] at z
      apply z.neg.change
      have := Rat.div_mul_cancel (a:=2*b-2*C) (show (2:Rat)≠0 by grind);grind
    exact unit2 h y ((e.cut h u).neg.change (by grind))
  have w : Small q (C^2-b^2) := by
    exact ((e.add (small r.sq)).neg).change (by grind)
  by_cases x : O q X
  · exact x
  have v := (a.large h x).1
  apply nonpole h (a:= -2) (twoO q).neg
  apply ((((a.B.add w).add (small ((twoO q).mul v))).sub
    (small (by simpa using integer q 7 : O q 7))).neg).base.change
  grind

theorem Second.seven (a : Second q X b C) (h : IsPrime q) (u : ¬O q C)
    (e : Small q (C*(2*b-C-2))) :
    q=7 ∧ O q (C-(26:Rat)/7) ∧ O q (X-C) := by
  have y := e.cut h u
  have w : Small q (C^2-(2*b-2)^2) :=
    nearSquare (e.neg.change (by grind)) (y.neg.change (by grind))
  have l : ¬O q b := fun z => u (((((twoO q).mul z).sub y).sub (twoO q)).change (by grind))
  have x : ¬O q X := by
    intro i
    apply l;apply tripleFactor h (a:= -4) (by simpa using (integer q 4).neg)
    apply ((((a.B.add w).add (small i.sq)).add (small (oneO q))).neg).base.change
    grind
  obtain ⟨v,g⟩ := a.large h x
  have f : Small q (b*(7*b-20)) := by
    apply ((((a.B.add w).add g).add (small (by simpa using integer q 5 : O q 5))).neg).change
    grind
  have eq : q=7 := by
    by_cases b7 : q=7
    · exact b7
    exact False.elim (l (unit7 h b7 (((f.cut h l).add
      (by simpa using integer q 20 : O q 20)).change (by grind))))
  have z := reducePole h l (f.exactAt (.inr eq))
  rw [show (q:Rat)=7 by rw [eq,Rat.natCast_ofNat]] at z
  have j := Rat.div_mul_cancel (a:=7*b-20) (show (7:Rat)≠0 by grind)
  have k := Rat.div_mul_cancel (a:=26) (show (7:Rat)≠0 by grind)
  exact ⟨eq,(((((twoO q).mul z).sub y)).change (by grind)),(v.add y).change (by grind)⟩
end Trident
