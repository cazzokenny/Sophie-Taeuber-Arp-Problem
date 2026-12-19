import Plus.StepPanFrame
import Plus.FivePrice
open Poly Junction Peel Few HalfNet Mixed
namespace Pan04
set_option maxHeartbeats 7000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

open Five (Co plus prod times diff val vp vz vs vm vd vt ev per len ar same sameVal good goodVal Bound bounded UnitI Small smallError deficit perVal arVal lenVal signCross endsOf Avoid noAffine valid validAt balance total smallFive)
def gap (s B : Rat) (v : Six Rat) (H : Rat → Six Rat) (t : Rat) :=
  10*form (H t) v - 6*s*B
structure Trial (p : Co) (B : Rat) (H : Rat → Six Rat) : Prop where
  peri : Bound (fun t => sum (H t))
  floor : ∀ t,UnitI t → 1≤sum (H t)
  eq : ∃ q : Co,∀ t, 10*area (H t)-6*B^2=val t p*val t q

structure Fit (p : Co) (s B : Rat) (v : Six Rat) (H : Rat → Six Rat) : Prop where
  neg : Small p (fun t => -gap s B v H t)
  lock : Small p (gap s B v H) → Small p (fun t => (s*sum (H t)-sum v*B)^2)

theorem mixedGap {s B : Rat} {v w : Six Rat} (h : 10*area v=6*s^2) :
    6*(s*sum w-sum v*B)^2 + (sum v)^2*(10*area w-6*B^2) ≤
      2*sum v*sum w*(10*form w v-6*s*B) := by
  have := key w v
  have := congrArg (fun y : Rat => sum w^2*y) h
  dsimp only at this
  grind

theorem fit {p : Co} {B : Rat} {H : Rat → Six Rat} {s : Int} {a : Box}
    (g : Tile s a) (h : Trial p B H) : Fit p s B (support a) H := by
  obtain ⟨q,e⟩ := h.eq
  have u := congrArg (fun y : Int => (y:Rat)) g.area
  simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat] at u
  have v : 10*area (support a)=6*(s:Rat)^2 := by rw [areaEq];exact u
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
def checkArea (B : Int) (p : Co) (h : Six Co) (q : Co) :=
  same (diff (times 10 (ar h)) [6*B^2]) (prod p q) && good (diff (per h) [1])
theorem makeTrial {B : Int} {p q : Co} {h : Six Co}
    (u : checkArea B p h q=true) : Trial p B (ev h) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp u
  constructor
  · simp only [←perVal];exact bounded _
  · intro t i
    have z := goodVal b t i
    rw [vd,perVal,vs,Rat.intCast_ofNat] at z;grind
  · refine ⟨q,fun t => ?_⟩
    have z := sameVal a t
    simp only [vd,vt,arVal,vs,Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_pow,vm] at z
    exact z
def Lock (p : Co) (s B : Rat) (h : Co) (X : Rat) :=
  Small p (fun t => (s*val t h-X*B)^2)

theorem Fit.hold {p : Co} {s B : Rat} {v : Six Rat} {h : Six Co}
    (f : Fit p s B v (ev h)) (u : Small p (gap s B v (ev h))) :
    Lock p s B (per h) (sum v) := by
  unfold Lock
  simp only [perVal]
  exact f.lock u

theorem Lock.add {p h k : Co} {s B X Y : Rat}
    (x : Lock p s B h X) (y : Lock p s B k Y) :
    Lock p s B (plus h k) (X+Y) := by
  unfold Lock at *
  apply ((x.add y).scaled (show (0:Rat)<2 by decide)).less
  intro t _
  rw [vp]
  have z := Lean.Grind.OrderedRing.sq_nonneg
    (a:= (s*val t h-X*B)-(s*val t k-Y*B))
  grind

theorem impossible {m : Nat} {s α β : Int} {h p : Co} {X B : Rat}
    (e : signCross p=true) (q : 1<m) (z : Avoid p m) (v : 0<s) (b : 0<β)
    (r : same h [α,β]=true) (u : Lock p s B h X) : False := by
  apply noAffine (α:=α) (B:=B) (X:=X) (endsOf e) q z
    (Rat.intCast_pos.mpr v) (Rat.intCast_pos.mpr b)
  unfold Lock at u
  apply u.less
  intro t _
  have w := sameVal r t
  rw [Five.val,vs] at w
  rw [w,Rat.mul_comm t];exact Rat.le_refl

end Pan04
