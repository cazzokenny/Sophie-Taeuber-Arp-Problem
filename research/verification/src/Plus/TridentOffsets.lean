import Plus.TridentThird
open Poly Contact Fork
namespace Trident
set_option maxHeartbeats 2500000
variable {p q : Nat} {b C D U : Rat}

theorem doubled (r : Right p b C D) (a : Third q U b C) (h : IsPrime q)
    (m : Link.Fee p (middle U b C)) : O q (2*(U+2*b+2)) := by
  by_cases u : O q C
  · have k : q≠p := fun e => by subst q;exact r.main u
    obtain ⟨i,g⟩ := m
    have z := Link.away r.prime h k (x:=middle U b C) (i:=6*i)
      (by rw [Rat.natCast_mul,Rat.natCast_ofNat,g])
    have v := a.regular h u
    apply ((((z.sub v.sq).add u.sq).add (v.mul (twoO _))).add (oneO _)).change
    unfold middle;grind
  have y : ¬O q U := by
    rcases r.cases h u with ⟨_,g⟩|⟨_,_,_,g⟩|⟨_,_,_,g⟩ <;> exact leftPole h u g a.B
  exact (twoO q).mul (a.A.cut h y)

theorem endRegular (r : Right p b C D) (a : Third q U b C) (h : IsPrime q)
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

theorem exceptionalOffsets (r : Right p b C D) (l : Link.Fee p (U*(U+2*b+2)-1))
    (m : Link.Fee p (middle U b C)) (lo : 0<2-U-C) (hi : 2-U-C<1)
    (a0 : 1<U+2*b+2) (a1 : U+2*b+2<3) (d0 : D<2) :
    3*(2-U-C)=2 ∧ 2*(U+2*b+2)=3 ∧ 3*D=5 := by
  have data (q : Nat) (h : IsPrime q) : Third q U b C :=
    ⟨((localize r.prime r.large h l).add (small (oneO _))).change (by grind),
      localize r.prime r.large h m⟩
  have bad : ∃ q,IsPrime q ∧ ¬O q (2-U-C) := by
    by_cases v : ∃ q,IsPrime q ∧ ¬O q (2-U-C)
    · exact v
    apply False.elim;apply Link.noTiny lo hi
    intro q h
    exact Classical.byContradiction (fun k => v ⟨q,h,k⟩)
  obtain ⟨j,h,k⟩ := bad
  obtain ⟨eq,d,x,y,z⟩ := Third.exception r (data j h) h k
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
      exact False.elim (n (Third.exception r (data q hq) hq v).1)
    exact u.add (unit3 hq n ((oneO _).change (by grind))))
  have g2 := oneBetween (x:=2*((U+2*b+2)/3)) (by grind) (by grind) (by
    intro q hq
    by_cases n : q=3
    · rw [show q=j by omega];exact (twoO _).mul y
    exact unit3 hq n ((doubled r (data q hq) hq m).change (by grind)))
  have v : 2*(U+2*b+2)=3 := by grind
  have g3 := oneBetween (x:=D-2/3) (by grind) (by grind) (by
    intro q hq
    by_cases n : q=3
    · rwa [show q=j by omega]
    exact (endRegular r (data q hq) hq d v n).sub (unit3 hq n ((twoO _).change (by grind))))
  grind
end Trident
