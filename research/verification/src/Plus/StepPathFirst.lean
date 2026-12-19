import Plus.StepPathCases
open Poly Trident
open Contact hiding total
open Fork hiding tip
open Narrow04 (p5)
namespace Path04
set_option maxHeartbeats 4300000
variable {q i : Nat} {a b c d C D U X x y t s : Rat}

/-- The usual leading-coefficient argument works whenever the coefficient
is a unit. This includes coefficient one at every auxiliary prime. -/
theorem unitCase (hp : IsPrime q) (u : ¬O q C)
    (l : Link.Fee 10 (4*U-b^2+2*b-2))
    (m : Link.Fee 10 (-2*U*(b+1)-C^2+4*b+4))
    (j : Nat) (n : ¬q∣j) (e : O q (2*b-(j:Rat)*C)) : False := by
  have z : ¬O q (b+1) := by
    intro k
    apply u;apply unit hp j n
    exact (((twoO _).mul (k.sub (oneO _))).sub e).change (by grind)
  have t := inverse hp z
  have k := Rat.mul_inv_cancel (b+1) (nz z)
  have y : O q (C*(b+1)⁻¹) := by
    apply unit hp j n
    exact ((twoO _).sub ((e.add (twoO _)).mul t)).change (by grind)
  have e1 := divide hp z (localFee hp m).base
  have e2 := divide hp z (localFee hp l).base
  have f : O q (2*U*(b+1)⁻¹) := by
    apply (((((twoO _).add (twoO _)).sub e1).mul t).sub y.sq).change
    have g := congrArg (fun v : Rat => v*((b+1)⁻¹)^2*U) k
    have x := congrArg (fun v : Rat => v*(b+1)⁻¹) k
    dsimp only at g x;grind
  apply z
  apply ((((f.add f).sub e2).add ((twoO q).add (twoO q))).sub
    (t.mul (by simpa using integer q 5 : O q 5))).change
  have x := congrArg (fun v : Rat => v*(b-3)) k
  dsimp only at x;grind


/-- A pole of C cannot coexist with an integral b even when
the coefficient in 2b - 5C is not a unit at five. -/
theorem integralB (u : ¬O 5 C) (z : O 5 b)
    (l : Link.Fee 10 (4*U-b^2+2*b-2))
    (m : Link.Fee 10 (-2*U*(b+1)-C^2+4*b+4)) : False := by
  have e := z.add (oneO 5)
  have v : soft 5 (4*U) :=
    ((((localFee p5 l).base.add (mild z.sq)).sub (mild ((twoO 5).mul z))).add
      (mild (twoO 5))).change (by grind)
  have w : soft 5 ((2*C)^2) := by
    have o : O 5 4 := by simpa using integer 5 4
    apply (((mild (o.mul (o.mul e))).sub ((localFee p5 m).base.mul o)).sub
      (v.mul ((twoO 5).mul e))).change
    grind
  exact u (unit2 p5 (by decide) (Fork.sq p5 w))

theorem firstSign (r : Edge b C D) (z : 0<C)
    (l : Link.Fee 10 (4*U-b^2+2*b-2))
    (m : Link.Fee 10 (-2*U*(b+1)-C^2+4*b+4)) : False := by
  have dead (q : Nat) (h : IsPrime q) (u : ¬O q C) (g : Lead q b C 1 2) : False :=
    unitCase h u l m 1 (Junction.nondiv (by decide) h.1) (by simpa using g.err)
  have v : ¬D≤1 := by
    rcases r.cases p5 r.main with ⟨_,g⟩|⟨_,_,_,g⟩|⟨_,j,_,_⟩
    · exact False.elim (dead 5 p5 r.main g)
    · exact False.elim (unitCase p5 r.main l m 2 (by decide) (by simpa using g.err))
    exact j
  have h := r.span
  have locked : D+2*C-1=1 := by
    apply oneBetween (by grind) (by grind)
    intro q hp
    suffices O q (D+2*C) from this.sub (oneO q)
    by_cases x : O q C
    · exact (r.both hp x).add ((twoO q).mul x)
    rcases r.cases hp x with ⟨_,g⟩|⟨_,d,_,_⟩|⟨_,_,a,_⟩
    · exact False.elim (dead q hp x g)
    · exact False.elim (v d)
    exact a
  have five : O 5 5 := by simpa using integer 5 5
  have t := (localFee p5 r.tipFee).base.1
  rw [endArea,if_neg v, Rat.natCast_ofNat] at t
  have fix : D+2*C=2 := by grind
  rw [fix] at t
  have w : O 5 (5*D) := unit2 p5 (by decide) ((t.add five).change (by grind))
  have y : O 5 (5*C) := unit2 p5 (by decide) (((five.add five).sub w).change (by grind))
  rcases r.cases p5 r.main with ⟨_,g⟩|⟨_,d,_,_⟩|⟨_,_,_,g⟩
  · exact dead 5 p5 r.main g
  · exact v d
  have ob : O 5 b := unit2 p5 (by decide) ((g.err.add y).change (by grind))
  exact integralB r.main ob l m

end Path04
