import Poly.Transfer
open Std Lean.Grind
namespace Band
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {a b c u v k z X Y Z : K}
theorem fourth (p : 0<a) (q : 0<k)
    (h : 24*a*c-4*b^2=216*a^2*k) (l : 4*b*c=12*a*b*k) :
    b=0 ∧ c=9*a*k := by
  have w := OrderedRing.mul_pos (OrderedRing.sq_pos (show a≠0 by grind)) q
  have y := OrderedRing.sq_nonneg (a:=b)
  by_cases m : b=0
  · have e : a*(c-9*a*k)=0 := by grind
    have f := Field.of_mul_eq_zero e
    grind
  have e : b*(c-3*a*k)=0 := by grind
  have t := Field.of_mul_eq_zero e
  rw [show c=3*a*k by grind] at h;grind

def weight (u v : K) := u^2+v^2+(u-v)^2
def bounded (a k u v z : K) := ∃ X Y Z : K,
  z≤X ∧ -z≤X ∧ z≤Y ∧ -z≤Y ∧ z≤Z ∧ -z≤Z ∧
  u^2*X+v^2*Y+(u-v)^2*Z=12*a*k^2
theorem read (h : bounded a k u v z) :
    weight u v*z≤12*a*k^2 ∧ -(12*a*k^2)≤weight u v*z := by
  obtain ⟨x,y,t,m,n,l,r,f,g,e⟩ := h
  have x1 := OrderedRing.mul_le_mul_of_nonneg_left m (OrderedRing.sq_nonneg (a:=u))
  have x2 := OrderedRing.mul_le_mul_of_nonneg_left n (OrderedRing.sq_nonneg (a:=u))
  have y1 := OrderedRing.mul_le_mul_of_nonneg_left l (OrderedRing.sq_nonneg (a:=v))
  have y2 := OrderedRing.mul_le_mul_of_nonneg_left r (OrderedRing.sq_nonneg (a:=v))
  have t1 := OrderedRing.mul_le_mul_of_nonneg_left f (OrderedRing.sq_nonneg (a:=u-v))
  have t2 := OrderedRing.mul_le_mul_of_nonneg_left g (OrderedRing.sq_nonneg (a:=u-v))
  unfold weight;grind

theorem excludeQuartic {t : K} (p : 0<a) (e : k=u*v*(u-v)) (ne : k≠0)
    (b : bounded a k u v z) (c : bounded a k u v t)
    (d : t-z= -(12*a*k*u)) : False := by
  obtain ⟨z1,z2⟩ := read b
  obtain ⟨t1,t2⟩ := read c
  have r : u≠0 := by intro h;rw [h] at e;grind
  have w : k*u≠0 := by intro h;have := Field.of_mul_eq_zero h;grind
  have g := congrArg (fun x => weight u v*x) d;dsimp only at g
  obtain ⟨i,j⟩ := Transfer.quarticImpossible u v
  have f := OrderedRing.sq_pos r
  have l := OrderedRing.sq_nonneg (a:=2*v-u)
  unfold weight at *
  have B : k*u*(v*(u-v))=k^2 := by rw [e];grind
  have D := congrArg (fun w => 24*a*w) B;dsimp only at D
  by_cases m : 0<k*u
  · have x := OrderedRing.mul_pos (OrderedRing.mul_pos p m)
      (show 0<u^2+v^2+(u-v)^2-2*v*(u-v) by grind)
    grind
  have x := OrderedRing.mul_pos (OrderedRing.mul_pos p (show 0< -(k*u) by grind))
    (show 0<u^2+v^2+(u-v)^2+2*v*(u-v) by grind)
  grind
#print axioms excludeQuartic
end Band
