import Plus.FiveRoot
import Plus.FivePoly
open Poly Few Mixed
namespace Five
set_option maxHeartbeats 2500000

def gap (s B : Rat) (v : Six Rat) (H : Rat → Six Rat) (t : Rat) :=
  5*form (H t) v - 6*s*B
structure Trial (p : Co) (B : Rat) (H : Rat → Six Rat) : Prop where
  peri : Bound (fun t => sum (H t))
  floor : ∀ t,UnitI t → 1≤sum (H t)
  eq : ∃ q : Co,∀ t, 5*area (H t)-6*B^2=val t p*val t q

structure Fit (p : Co) (s B : Rat) (v : Six Rat) (H : Rat → Six Rat) : Prop where
  neg : Small p (fun t => -gap s B v H t)
  lock : Small p (gap s B v H) → Small p (fun t => (s*sum (H t)-sum v*B)^2)

theorem mixedGap {s B : Rat} {v w : Six Rat} (h : 5*area v=6*s^2) :
    6*(s*sum w-sum v*B)^2 + (sum v)^2*(5*area w-6*B^2) ≤
      2*sum v*sum w*(5*form w v-6*s*B) := by
  have := key w v
  have := congrArg (fun y : Rat => sum w^2*y) h
  dsimp only at this
  grind

theorem fit {p : Co} {B : Rat} {H : Rat → Six Rat} {s : Int} {a : Box}
    (g : Tile s a) (h : Trial p B H) : Fit p s B (support a) H := by
  obtain ⟨q,e⟩ := h.eq
  have u := congrArg (fun y : Int => (y:Rat)) g.area
  simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat] at u
  have v : 5*area (support a)=6*(s:Rat)^2 := by rw [areaEq];exact u
  have r := Rat.intCast_pos.mpr g.pos
  have z := Rat.mul_pos r r
  have x := perimeter (lengths g.ok) (by grind)
  have k : ∀ t, 6*((s:Rat)*sum (H t)-sum (support a)*B)^2 +
      (sum (support a))^2*(val t p*val t q) ≤
      2*sum (support a)*sum (H t)*gap s B (support a) H t := by
    intro t;rw [←e t];exact mixedGap v
  constructor
  · apply deficit (q:=q) x h.floor
    intro t _
    have := k t
    have y : ∀ w : Rat, 0≤w^2 := by
      intro w;by_cases l : 0≤w
      · have := Rat.mul_le_mul_of_nonneg_left l l;grind
      have j : 0≤ -w := by grind
      have := Rat.mul_le_mul_of_nonneg_left j j;grind
    have := y ((s:Rat)*sum (H t)-sum (support a)*B)
    grind
  intro m
  have i := (m.mulBound h.peri (fun t a => by have := h.floor t a;grind)).scaled
      (show 0<2*sum (support a) by grind)
  have j := smallError p (times (-1) q) x
  apply Small.divide (show (0:Rat)<6 by decide)
  apply (i.add j).less
  intro t _
  simp only [vt,Rat.intCast_neg,Rat.intCast_ofNat]
  have := k t
  grind
end Five
