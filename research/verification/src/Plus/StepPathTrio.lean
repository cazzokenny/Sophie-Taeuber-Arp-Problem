import Plus.StepPathFirst
import Plus.StepPathThird
import Plus.StepPathFourth
open Poly Trident
open Contact hiding total
open Fork hiding tip
open Narrow04 (p5)
namespace Path04
set_option maxHeartbeats 4300000
variable {q i : Nat} {a b c d C D U X x y t s : Rat}

theorem noUnitTen (f : Fits 10 a b c d)
    (v : tip a b+3*mid (-d) (-c) (-b)=1) : False := by
  obtain ⟨i,h⟩ := f.left.fee
  obtain ⟨j,k⟩ := f.high.fee
  have e : (10:Nat)=3*(2*i+6*j) := Rat.natCast_inj.mp (by
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at *
    grind)
  omega

private theorem shiftFee {x y : Rat} (h : Link.Fee 10 x) (e : x=y) : Link.Fee 10 y := e ▸ h

theorem orientTen (v : Path a b c d)
    (f : Fits 10 a b c d) (o : 0≤b+c) : False := by
  have r := dataOf v f o
  have j := v.first;have k := v.middle;have w := v.last
  unfold inside at j k w
  have t := v.east;have u := v.north
  have l := f.left.fee
  have m := f.low.fee
  have g := addFee l m
  simp only [tip,mid] at l m g
  rw [show max (-(b+c)) 0=0 by grind] at m g
  by_cases z : 0≤a+b
  · rw [show max (a+b) 0=a+b by grind] at l
    by_cases y : 0≤a
    · rw [show max a 0=a by grind] at l
      rw [show max (-a) 0=0 by grind] at m
      apply firstSign (U:=1+a) r (by grind)
      · exact shiftFee l (by grind)
      · exact shiftFee m (by grind)
    rw [show max a 0=0 by grind] at l
    rw [show max (-a) 0= -a by grind] at m
    apply secondSign (X:=1+a+b) r (by grind) _ _ (by grind) (by grind)
    · exact shiftFee l (by grind)
    · exact shiftFee m (by grind)
  rw [show max (a+b) 0=0 by grind] at l g
  by_cases y : 0≤a
  · rw [show max a 0=a by grind] at l g
    rw [show max (-a) 0=0 by grind] at g
    have A : Link.Fee 10 ((1+a)*(1+a+2*b+2)-1) := by exact shiftFee l (by grind)
    have B : Link.Fee 10 (middle (1+a) b (1-c)) := by unfold middle;exact shiftFee g (by grind)
    obtain ⟨e1,e2,e3⟩ := thirdSign r A B (by grind) (by grind)
      (by grind) (by grind) (by grind)
    exact noUnitTen f (endIdentity o (by grind) e2 e3 y (by grind))
  rw [show max a 0=0 by grind] at l g
  rw [show max (-a) 0= -a by grind] at g
  apply fourthSign (U:=1+a) r
  · exact shiftFee l (by grind)
  · unfold middle;exact shiftFee g (by grind)


/-- At ten the four outer weights already exclude a triple Y.
In particular no assumption about congruence is used here. -/
theorem noTrioTen (v : Path a b c d) : ¬Fits 10 a b c d := by
  intro f
  by_cases o : 0≤b+c
  · exact orientTen v f o
  exact orientTen v.reverse f.reverse (by grind)

#print axioms noTrioTen

end Path04
