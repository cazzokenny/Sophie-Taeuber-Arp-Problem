import Plus.StepPathCases
open Poly Trident
open Contact hiding total
open Fork hiding tip
open Narrow04 (p5)
namespace Path04
set_option maxHeartbeats 4300000
variable {q i : Nat} {a b c d C D U X x y t s : Rat}

theorem tailEq (h : IsPrime q) (u : ¬O q C) (g : Lead q b C t s)
    (m : Small q (middle U b C)) (l : soft q (U*(U+b))) :
    soft q ((t^2-4)*C^2+2*t*(s+4)*C) := by
  have v := Fork.cut h (leftPole h u g m) l
  have f : soft q (U^2-b^2) := ((l.mul (twoO q)).sub (mild v.sq)).change (by grind)
  apply ((((m.base.sub f).sub (mild (threeO q))).mul (by simpa using integer q 4 : O q 4)).sub
    g.sq.base).sub (mild (g.err.mul (by simpa using integer q 8 : O q 8))) |>.change
  unfold middle;grind

theorem fourthSign (r : Edge b C D) (l : Link.Fee 10 (2*(U*(U+b))))
    (m : Link.Fee 10 (middle U b C)) : False := by
  have hp := p5
  have dead (q : Nat) (h : IsPrime q) (u : ¬O q C) (g : Lead q b C 1 2) : False := by
    have f := tailEq h u g (localFee h m) (halfFee h l)
    exact u (tripleFactor h (a:= -4) (by simpa using (integer q 4).neg)
      (((mild (O.zero q)).sub f).change (by grind)))
  have d : D≤1 := by
    rcases r.cases hp r.main with ⟨_,g⟩|⟨_,v,_,_⟩|⟨_,_,_,g⟩
    · exact False.elim (dead 5 hp r.main g)
    · exact v
    have f := tailEq hp r.main g (localFee hp m) (halfFee hp l)
    have a : O 5 (21*C+60) := Fork.cut hp r.main (f.change (by grind))
    have b1 : O 5 (21*C) := (a.sub (by simpa using integer 5 60 : O 5 60)).change (by grind)
    have c1 : O 5 (7*C) := unit3 hp (by omega) (b1.change (by grind))
    exact False.elim (r.main (unit hp 7 (by decide) (by simpa using c1)))
  have i := r.span
  apply Link.noTiny (x:=C+D-1) (by grind) (by grind)
  intro q h
  suffices O q (C+D) from this.sub (oneO q)
  by_cases u : O q C
  · exact u.add (r.both h u)
  rcases r.cases h u with ⟨_,g⟩|⟨_,_,j,_⟩|⟨_,w,_,_⟩
  · exact False.elim (dead q h u g)
  · exact j
  exact False.elim (w d)

end Path04
