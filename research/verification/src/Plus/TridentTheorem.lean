import Plus.TridentEnds
import Plus.TridentSecond
import Plus.TridentOffsets
import Plus.DoublePrime
open Poly Contact Fork
namespace Trident
set_option maxHeartbeats 3800000
variable {p : Nat} {a b c d : Rat}

theorem noUnit (hp : IsPrime p) (lp : 11≤p) (f : Fits p a b c d)
    (v : tip a b+3*mid (-d) (-c) (-b)=1) : False := by
  obtain ⟨i,h⟩ := f.left.fee
  obtain ⟨j,k⟩ := f.high.fee
  have t := congrArg (fun z : Rat => p*z) v
  dsimp only at t
  have e : p=3*(2*i+6*j) := Rat.natCast_inj.mp (by
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
    grind)
  exact largeNotSmall hp (by omega) ⟨_,e⟩

theorem endIdentity (o : 0≤b+c) (g : 3*(c-a)=2)
    (h : 2*(1+a+2*b+2)=3) (k : 3*(1-d)=5)
    (l : 0≤a) (z : a+b<0) : tip a b+3*mid (-d) (-c) (-b)=1 := by
  unfold tip mid
  rw [show max a 0=a by grind,show max (a+b) 0=0 by grind,
    show max (- -d) 0=0 by grind,show max (-(-c + -b)) 0=b+c by grind]
  have c0 : c=a+2/3 := by grind
  have b0 : b= -3/4-a/2 := by grind
  have d0 : d= -2/3 := by grind
  rw [c0,b0,d0]
  grind

private theorem feeChange {x y : Rat} (h : Link.Fee p x) (e : x=y) : Link.Fee p y := e ▸ h

theorem oriented (hp : IsPrime p) (lp : 11≤p) (v : Path a b c d)
    (f : Fits p a b c d) (o : 0≤b+c) : False := by
  have r := rightData hp lp v f o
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
      apply caseI (U:=1+a) r
      · exact feeChange l (by grind)
      · exact feeChange m (by grind)
    rw [show max a 0=0 by grind] at l
    rw [show max (-a) 0= -a by grind] at m
    apply caseII (X:=1+a+b) r (by grind) _ _ (by grind) (by grind)
    · exact feeChange l (by grind)
    · exact feeChange m (by grind)
  rw [show max (a+b) 0=0 by grind] at l g
  by_cases y : 0≤a
  · rw [show max a 0=a by grind] at l g
    rw [show max (-a) 0=0 by grind] at g
    have A : Link.Fee p ((1+a)*(1+a+2*b+2)-1) := by exact feeChange l (by grind)
    have B : Link.Fee p (middle (1+a) b (1-c)) := by unfold middle;exact feeChange g (by grind)
    obtain ⟨e1,e2,e3⟩ := exceptionalOffsets r A B (by grind) (by grind)
      (by grind) (by grind) (by grind)
    exact noUnit hp lp f (endIdentity o (by grind) e2 e3 y (by grind))
  rw [show max a 0=0 by grind] at l g
  rw [show max (-a) 0= -a by grind] at g
  apply caseIV (U:=1+a) r
  · exact feeChange l (by grind)
  · unfold middle;exact feeChange g (by grind)

/-- Study 05, theorem on the triple Y. Reversing the path handles the
other orientation of the middle junction. Only the four proper outer
weights are used. The fifth weight and noncongruence are unnecessary. -/
theorem noTripleY (hp : IsPrime p) (lp : 11≤p) (v : Path a b c d) :
    ¬Fits p a b c d := by
  intro f
  by_cases o : 0≤b+c
  · exact oriented hp lp v f o
  exact oriented hp lp v.reverse f.reverse (by grind)
end Trident
