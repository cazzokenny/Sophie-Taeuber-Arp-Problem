import Plus.StepPathCases
open Poly Trident
open Contact hiding total
open Fork hiding tip
open Narrow04 (p5)
namespace Path04
set_option maxHeartbeats 4300000
variable {q i : Nat} {a b c d C D U X x y t s : Rat}

theorem anomaly (r : Edge b C D) (a : Third q U b C) (h : IsPrime q)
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

theorem doubledAt (r : Edge b C D) (a : Third q U b C) (h : IsPrime q)
    (m : Link.Fee 10 (middle U b C)) : O q (2*(U+2*b+2)) := by
  by_cases u : O q C
  · have k : q≠5 := fun e => by subst q;exact r.main u
    have z := awayFive h k m
    have v := a.regular h u
    apply ((((z.sub v.sq).add u.sq).add (v.mul (twoO _))).add (oneO _)).change
    unfold middle;grind
  have y : ¬O q U := by
    rcases r.cases h u with ⟨_,g⟩|⟨_,_,_,g⟩|⟨_,_,_,g⟩ <;> exact leftPole h u g a.B
  exact (twoO q).mul (a.A.cut h y)

theorem backRegular (r : Edge b C D) (a : Third q U b C) (h : IsPrime q)
    (d : ¬D≤1) (f : 2*(U+2*b+2)=3) (k : q≠3) : O q D := by
  by_cases u : O q C
  · exact r.both h u
  by_cases w : O q D
  · exact w
  have g := makeLead (b:=b) h u (by simpa using integer q 5 : O q 5)
    (twoO q) (r.third h w d).2
  obtain ⟨z,_,e⟩ := a.eqn h u g
  have t : q≠2 := by
    intro eq
    have y := O.divides z (k:=2) (a:=3)
      (by rw [Rat.natCast_ofNat,Rat.natCast_ofNat,f]) (m:=1) (by rw [eq];decide)
    rw [eq] at y;exact (by decide : ¬2^1∣3) y
  have y := (thirdResidue h (C:=C) (e.change (by grind))).1
  exact False.elim (u (unit2 h t (unit2 h t (unit3 h k (y.change (by grind))))))

theorem thirdSign (r : Edge b C D) (l : Link.Fee 10 (U*(U+2*b+2)-1))
    (m : Link.Fee 10 (middle U b C)) (lo : 0<2-U-C) (hi : 2-U-C<1)
    (a0 : 1<U+2*b+2) (a1 : U+2*b+2<3) (d0 : D<2) :
    3*(2-U-C)=2 ∧ 2*(U+2*b+2)=3 ∧ 3*D=5 := by
  have data (q : Nat) (h : IsPrime q) : Third q U b C :=
    ⟨((localFee h l).add (small (oneO _))).change (by grind),
      localFee h m⟩
  have bad : ∃ q,IsPrime q ∧ ¬O q (2-U-C) := by
    by_cases v : ∃ q,IsPrime q ∧ ¬O q (2-U-C)
    · exact v
    apply False.elim;apply Link.noTiny lo hi
    intro q h
    exact Classical.byContradiction (fun k => v ⟨q,h,k⟩)
  obtain ⟨j,h,k⟩ := bad
  obtain ⟨eq,d,x,y,z⟩ := anomaly r (data j h) h k
  have f := Rat.div_mul_cancel (a:=1) (show (3:Rat)≠0 by grind)
  have f2 := Rat.div_mul_cancel (a:=2) (show (3:Rat)≠0 by grind)
  have f3 := Rat.div_mul_cancel (a:=U+2*b+2) (show (3:Rat)≠0 by grind)
  have g1 := oneBetween (x:=2-U-C+1/3) (by grind) (by grind) (by
    intro q hq
    by_cases n : q=3
    · rwa [show q=j by omega]
    have u : O q (2-U-C) := by
      by_cases v : O q (2-U-C)
      · exact v
      exact False.elim (n (anomaly r (data q hq) hq v).1)
    exact u.add (unit3 hq n ((oneO _).change (by grind))))
  have g2 := oneBetween (x:=2*((U+2*b+2)/3)) (by grind) (by grind) (by
    intro q hq
    by_cases n : q=3
    · rw [show q=j by omega];exact (twoO _).mul y
    exact unit3 hq n ((doubledAt r (data q hq) hq m).change (by grind)))
  have v : 2*(U+2*b+2)=3 := by grind
  have g3 := oneBetween (x:=D-2/3) (by grind) (by grind) (by
    intro q hq
    by_cases n : q=3
    · rwa [show q=j by omega]
    exact (backRegular r (data q hq) hq d v n).sub (unit3 hq n ((twoO _).change (by grind))))
  grind

end Path04
