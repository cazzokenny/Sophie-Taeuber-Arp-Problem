import Std
open Std Lean.Grind
namespace Frame68
set_option maxHeartbeats 1600000
variable {K : Type} [CommRing K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {x w k H L R : K}

def leftCost (x w : K) := (5*x-1)*w^2-2*x*w+x-x^2
def rightCost (a w : K) := (5*a-1)*w^2-2*a*w-a*(1-a)

theorem variation (s : 2≤5*x) (v : x≤w) :
    0≤(5*x-1)*(w^2-x^2)-2*x*(w-x) := by
  have a := OrderedRing.mul_nonneg (show 0≤5*x-1 by grind) (show 0≤w-x by grind)
  have b := OrderedRing.mul_nonneg (show 0≤2*x by grind) (show 0≤5*x-2 by grind)
  have := OrderedRing.mul_nonneg (show 0≤w-x by grind)
    (show 0≤(5*x-1)*(w-x)+2*x*(5*x-2) by grind)
  grind

theorem leftLarge (p : 0<x) (s : 2≤5*x) (v : x≤w) : 0<leftCost x w := by
  have a := OrderedRing.sq_nonneg (a:=5*x-2)
  have := OrderedRing.mul_pos p (show 0<5*x^2-4*x+1 by grind)
  have t := variation s v
  unfold leftCost;grind

theorem leftMiddle (p : 0<x) (a : 3≤10*x) (b : 5*x≤2) (w : K) : 0<leftCost x w := by
  have t := OrderedRing.mul_nonneg (show 0≤10*x-3 by grind) (show 0≤7-10*x by grind)
  have f := OrderedRing.mul_pos p (show 0<5*x-5*x^2-1 by grind)
  have s := OrderedRing.sq_nonneg (a:=(5*x-1)*w-x)
  have e : 0<(5*x-1)*leftCost x w := by unfold leftCost;grind
  by_cases h : 0<leftCost x w
  · exact h
  have z := OrderedRing.mul_nonneg (show 0≤5*x-1 by grind) (show 0≤ -leftCost x w by grind)
  grind

theorem rightLarge (s : 7≤10*x) (v : x≤w) : 0<rightCost x w := by
  have p : 0<x := by grind
  have t := variation (show 2≤5*x by grind) v
  have a := OrderedRing.mul_nonneg (show 0≤10*x-7 by grind) (show 0≤10*x+3 by grind)
  have := OrderedRing.mul_pos p (show 0<5*x^2-2*x-1 by grind)
  unfold rightCost;grind

theorem noSpanThree (p : 0<x) (a : w^2=2*k) (b : 2*H=10*k+1)
    (l : 2*x*L=2*k+x^2) (r : 2*(1-x)*R=2*k+(1-x)*(1+x))
    (u : x≤w) (v : 1-x≤w) (m : H-L≤w) (n : H-R≤w) : False := by
  have t : leftCost x w≤0 := by
    have := OrderedRing.mul_nonneg (show 0≤2*x by grind) (show 0≤w-(H-L) by grind)
    have e : leftCost x w=2*x*(H-L-w) := by
      unfold leftCost
      rw [a]
      have h : 2*x*H=x*(10*k+1) := by rw [←b];grind
      grind
    grind
  by_cases j : 2≤5*x
  · have := leftLarge p j u;grind
  by_cases h : 3≤10*x
  · have := leftMiddle p h (by grind) w;grind
  have d := rightLarge (show 7≤10*(1-x) by grind) v
  have e : rightCost (1-x) w=2*(1-x)*(H-R-w) := by
    unfold rightCost;rw [a]
    have f : 2*(1-x)*H=(1-x)*(10*k+1) := by rw [←b];grind
    grind
  have := OrderedRing.mul_nonneg (show 0≤2*(1-x) by grind) (show 0≤w-(H-R) by grind)
  grind

theorem pathToRows {p q : K}
    (u : x*p=k) (v : (1-x)*q=k) (l : 2*L=2*p+x) (r : 2*R=2*q+1+x)
    (a : w^2=2*k) (b : 2*H=10*k+1) (c : 0<x)
    (z : x≤w) (t : 1-x≤w) (m : H-L≤w) (n : H-R≤w) : False := by
  apply noSpanThree c a b _ _ z t m n
  · rw [show 2*x*L=x*(2*L) by grind,l];grind
  rw [show 2*(1-x)*R=(1-x)*(2*R) by grind,r];grind
end Frame68
