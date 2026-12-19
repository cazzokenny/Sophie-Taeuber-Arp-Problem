import Plus.TridentLead
open Poly Contact Fork
namespace Trident
set_option maxHeartbeats 2200000
variable {q p : Nat} {b C D t s U : Rat}

theorem caseI (r : Right p b C D) (l : Link.Fee p (4*U-b^2+2*b-2))
    (m : Link.Fee p (-2*U*(b+1)-C^2+4*b+4)) : False := by
  have hp := r.prime
  have lp := r.large
  have u := r.main
  have h : ∃ j : Nat, 0<j ∧ j<p ∧ O p (2*b-(j:Rat)*C) := by
    rcases r.cases hp u with ⟨_,f⟩|⟨_,_,_,f⟩|⟨_,_,_,f⟩
    · exact ⟨1,by decide,by omega,by simpa using f.err⟩
    · exact ⟨2,by decide,by omega,by simpa using f.err⟩
    exact ⟨5,by decide,by omega,by simpa using f.err⟩
  obtain ⟨j,a,w,e⟩ := h
  have n := Junction.nondiv a w
  have z : ¬O p (b+1) := by
    intro k
    apply u;apply unit hp j n
    exact (((twoO _).mul (k.sub (oneO _))).sub e).change (by grind)
  have t := inverse hp z
  have k := Rat.mul_inv_cancel (b+1) (nz z)
  have y : O p (C*(b+1)⁻¹) := by
    apply unit hp j n
    exact ((twoO _).sub ((e.add (twoO _)).mul t)).change (by grind)
  have e1 := divide hp z (localize hp lp hp m).base
  have e2 := divide hp z (localize hp lp hp l).base
  have f : O p (2*U*(b+1)⁻¹) := by
    apply (((((twoO _).add (twoO _)).sub e1).mul t).sub y.sq).change
    have g := congrArg (fun v : Rat => v*((b+1)⁻¹)^2*U) k
    have x := congrArg (fun v : Rat => v*(b+1)⁻¹) k
    dsimp only at g x;grind
  apply z
  apply ((((f.add f).sub e2).add ((twoO p).add (twoO p))).sub
    (t.mul (by simpa using integer p 5 : O p 5))).change
  have x := congrArg (fun v : Rat => v*(b-3)) k
  dsimp only at x;grind

theorem lastEq (h : IsPrime q) (u : ¬O q C) (g : Lead q b C t s)
    (m : Small q (middle U b C)) (l : Small q (U*(U+b))) :
    soft q ((t^2-4)*C^2+2*t*(s+4)*C) := by
  have v := l.cut h (leftPole h u g m)
  have f : Small q (U^2-b^2) := (nearSquare (x:=U) (y:= -b) (l.change (by grind)) (v.change (by grind))).change (by grind)
  apply ((((m.sub f).sub (small (threeO q))).mul (by simpa using integer q 4 : O q 4)).sub
    g.sq).sub (small (g.err.mul (by simpa using integer q 8 : O q 8))) |>.base.change
  unfold middle;grind

theorem caseIV (r : Right p b C D) (l : Link.Fee p (2*(U*(U+b))))
    (m : Link.Fee p (middle U b C)) : False := by
  have hp := r.prime;have lp := r.large
  have dead (q : Nat) (h : IsPrime q) (u : ¬O q C) (g : Lead q b C 1 2) : False := by
    have f := lastEq h u g (localize hp lp h m) (half hp lp h l)
    exact u (tripleFactor h (a:= -4) (by simpa using (integer q 4).neg)
      (((mild (O.zero q)).sub f).change (by grind)))
  have d : D≤1 := by
    rcases r.cases hp r.main with ⟨_,g⟩|⟨_,v,_,_⟩|⟨_,_,_,g⟩
    · exact False.elim (dead p hp r.main g)
    · exact v
    have f := lastEq hp r.main g (localize hp lp hp m) (half hp lp hp l)
    have a : O p (21*C+60) := Fork.cut hp r.main (f.change (by grind))
    have b1 : O p (21*C) := (a.sub (by simpa using integer p 60 : O p 60)).change (by grind)
    have c1 : O p (7*C) := unit3 hp (by omega) (b1.change (by grind))
    exact False.elim (r.main (unit hp 7 (Junction.nondiv (by decide) (by omega)) (by simpa using c1)))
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

end Trident
