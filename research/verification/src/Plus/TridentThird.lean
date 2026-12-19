import Plus.TridentLead
open Poly Contact Fork
namespace Trident
set_option maxHeartbeats 2200000
variable {p q : Nat} {U b C D t s : Rat}

structure Third (q : Nat) (U b C : Rat) : Prop where
  A : Small q (U*(U+2*b+2))
  B : Small q (middle U b C)

theorem Third.regular (a : Third q U b C) (h : IsPrime q) (w : O q C) :
    O q U := by
  have v : O q U := by
    by_cases u : O q U
    · exact u
    have g := a.A.cut h u
    apply nonpole h (a:= -2) (twoO q).neg
    apply ((((a.B.add (small w.sq)).sub (small (g.mul (twoO q)))).add
      (small (oneO q)))).base.change
    unfold middle;grind
  exact v

theorem Third.eqn (a : Third q U b C) (h : IsPrime q) (u : ¬O q C)
    (g : Lead q b C t s) :
    O q (U+2*b+2) ∧ O q (U+t*C) ∧ soft q ((t^2-1)*C^2+2*t*(s+3)*C) := by
  have y := leftPole h u g a.B
  have v := a.A.cut h y
  have w : Small q (U^2-(-(2*b+2))^2) :=
    nearSquare (a.A.change (by grind)) (v.change (by grind))
  refine ⟨v,((v.sub g.err).sub (twoO q)).change (by grind),?_⟩
  have z : O q 7 := by simpa using integer q 7
  apply ((((a.B.sub w).sub g.sq).sub (small (g.err.mul (sixO q)))).sub (small z)).base.change
  unfold middle;grind

theorem Third.impossible (a : Third q U b C) (h : IsPrime q) (u : ¬O q C)
    (g : Lead q b C 2 0) : False :=
  u (tripleFactor h (a:=4) (by simpa using integer q 4)
    ((a.eqn h u g).2.2.change (by grind)))

theorem thirdResidue (h : IsPrime q) (v : soft q (24*C^2+50*C)) :
    O q (12*C) ∧ (¬O q (4*C) → q=3 ∧ O q (4*C+1/3)) := by
  have m : soft q (2*C*(12*C+25)) := v.change (by grind)
  have j : O q 25 := by simpa using integer q 25
  have p : O q (12*C) := by
    by_cases u : O q (2*C)
    · exact ((sixO q).mul u).change (by grind)
    exact ((Fork.cut h u m).sub j).change (by grind)
  refine ⟨p,?_⟩
  intro x
  have k : q=3 := by
    by_cases w : q=3
    · exact w
    exact False.elim (x (unit3 h w (p.change (by grind))))
  have n : ¬O q (2*C) := fun z => x ((z.add z).change (by grind))
  have r := cut3 h n m k
  have e := Rat.div_mul_cancel (a:=12*C+25) (show (3:Rat)≠0 by grind)
  have f := Rat.div_mul_cancel (a:=1) (show (3:Rat)≠0 by grind)
  exact ⟨k,(r.sub (by simpa using integer q 8 : O q 8)).change (by grind)⟩

theorem Third.exception (r : Right p b C D) (a : Third q U b C) (h : IsPrime q)
    (w : ¬O q (2-U-C)) :
    q=3 ∧ ¬D≤1 ∧ O q (2-U-C+1/3) ∧ O q ((U+2*b+2)/3) ∧ O q (D-2/3) := by
  have u : ¬O q C := by
    intro v
    exact w (((twoO _).sub (a.regular h v)).sub v)
  rcases r.cases h u with ⟨_,g⟩|⟨_,_,_,g⟩|⟨_,d,t,g⟩
  · have k := (a.eqn h u g).2.1
    exact False.elim (w (((twoO _).sub k).change (by grind)))
  · exact False.elim (a.impossible h u g)
  obtain ⟨_,x,e⟩ := a.eqn h u g
  have b0 : ¬O q (4*C) := fun v => w ((((twoO _).sub x).add v).change (by grind))
  obtain ⟨k,y⟩ := (thirdResidue h (C:=C) (e.change (by grind))).2 b0
  have f := Rat.div_mul_cancel (a:=1) (show (3:Rat)≠0 by grind)
  have f2 := Rat.div_mul_cancel (a:=2) (show (3:Rat)≠0 by grind)
  refine ⟨k,d,(((twoO _).sub x).add y).change (by grind),
    cut3 h (leftPole h u g a.B) a.A.base k,?_⟩
  apply unit2 h (by omega)
  exact ((((twoO q).mul t).sub y).sub (oneO q)).change (by grind)
end Trident
