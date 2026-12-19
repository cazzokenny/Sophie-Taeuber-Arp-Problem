import Plus.WidthFlux
open Lean.Grind
namespace Drift
set_option maxHeartbeats 1500000
variable {s t : V Rat} {p g : Rat}

theorem short (a : valid s) (b : Q s=3*p)
    (h : p≤g*L s) (l : 0<p) (k : 0<g) :
    0≤s.y ∧ s.y≤6*g ∧ 0≤s.z ∧ s.z≤6*g ∧ -3*g≤s.v ∧ s.v≤3*g := by
  have e := (magnitude a).2
  unfold valid at a
  have p1 := Rat.mul_le_mul_of_nonneg_right h (show 0≤s.y+s.z by grind)
  have p2 := Rat.mul_nonneg (show 0≤s.x-s.v by grind) (show 0≤s.y+s.z by grind)
  have p3 := Rat.mul_le_mul_of_nonneg_left e (Rat.le_of_lt k)
  rw [b] at p3
  have p4 := Rat.mul_le_mul_of_nonneg_left p2 (Rat.le_of_lt k)
  have p5 : s.y+s.z≤6*g := by
    by_cases r : 6*g<s.y+s.z
    · have := Rat.mul_lt_mul_of_pos_left r l
      unfold L at h p1;grind
    grind
  grind

theorem absSq {x y : Rat} (a : -y≤x) (b : x≤y) : x^2≤y^2 := by
  have := Rat.mul_nonneg (show 0≤x+y by grind) (show 0≤y-x by grind);grind

theorem large (a : valid s) (b : valid t) (e : Q s=3*p) (f : Q t=3*p)
    (h : p≤g*L s) (w : L s=L t) (l : 0<p) (k : 0<g) :
    distance s t≤144*g^2 := by
  have u := short a e h l k
  have v := short b f (by rw [←w];exact h) l k
  have d := absSq (x:=s.v-t.v) (y:=6*g) (by grind) (by grind)
  have m := absSq (x:=s.y-t.y) (y:=6*g) (by grind) (by grind)
  have n := absSq (x:=s.z-t.z) (y:=6*g) (by grind) (by grind)
  unfold L at w
  have i := absSq (x:=s.x-t.x) (y:=6*g) (by grind) (by grind)
  have q := OrderedRing.sq_nonneg (a:=s.x-t.x+(s.y-t.y)+(s.z-t.z))
  have r := OrderedRing.sq_nonneg (a:=g)
  rw [dist];simp only [subV,Q];grind
#print axioms large
end Drift
