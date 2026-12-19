import Plus.MixedBound
open Std Lean.Grind
namespace Mixed
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {T : K} {p q b : Six K}

theorem equalScale (l : sides (C p)) (r : sides (C q)) (u : area p=T)
    (v : area q=T) (h : below q b) (w : 0<T) (g : dot (C p) b≤T) : related p q 1 := by
  have a : 0<area p := by rw [u];exact w
  have d : 0<area q := by rw [v];exact w
  have e : T^2=area p*area q := by rw [u,v];grind
  have k := mixed l r (show 0≤area p by grind) d h e
  have z := equality l r a d h e (by grind)
  have j := key p q;rw [u,v] at j
  have m : form p q≤dot (C p) b := monotone l h
  have f := OrderedRing.mul_pos (perimeter r d) (perimeter l a)
  have y := OrderedRing.mul_le_mul_of_nonneg_left (show form p q≤T by grind)
    (show 0≤sum q*sum p by grind)
  apply relatedOf z _ (perimeter r d)
  by_cases t : sum q=sum p
  · rw [t];grind
  have := OrderedRing.mul_pos (OrderedRing.sq_pos (show sum q-sum p≠0 by grind)) w
  grind

theorem side504 (l : sides (C p)) (r : sides (C q)) (u : 0<area p)
    (w B : K) (v : 0<area q) (t : 3*area q=2*w) (h : below q b)
    (e : 3*B^2=2*w*area p) : B≤dot (C p) b := by
  apply mixed l r (by grind) v h
  have := congrArg (fun z => z*area p) t;dsimp only at this;grind
#print axioms equalScale
end Mixed
