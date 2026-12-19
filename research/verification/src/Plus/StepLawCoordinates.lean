import Plus.StepLawPrimitive
open Poly Peel Gaps05
namespace Curve05
set_option maxHeartbeats 1400000
variable {x y z : Rat} {p s : Nat} {a b c i j : Int}

structure Sums (s : Nat) (a b c : Int) (x y z : Rat) : Prop where
  first : (x+y)*s=(a:Rat)
  second : (x+z)*s=(b:Rat)
  last : (y+z)*s=(c:Rat)

theorem recover (l : 0<s) (e : sc (2*s:Nat) x (a+b-c)) :
    ∃ y z : Rat, Sums s a b c x y z := by
  have n := Rat.natCast_pos.mpr l
  unfold sc at e
  simp only [Rat.intCast_sub,Rat.intCast_add,Rat.intCast_natCast,Rat.natCast_mul,
    Rat.natCast_ofNat] at e
  have r := Rat.div_mul_cancel (a:=(a:Rat)) (show (s:Rat)≠0 by grind)
  have t := Rat.div_mul_cancel (a:=(b:Rat)) (show (s:Rat)≠0 by grind)
  exact ⟨a/s-x,b/s-x,by constructor <;> grind⟩

theorem Sums.radicals (t : Sums s a b c x y z) (l : 0<s) (u : Normal p i j s a b c) :
    Radicals (left p i) (right p i j) x y z := by
  have f := congrArg (fun k : Int => (k:Rat)) u.gapA
  have g := congrArg (fun k : Int => (k:Rat)) u.gapC
  simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_natCast,Rat.intCast_sub,
    Rat.intCast_ofNat] at f g
  obtain ⟨a1,b1,c1⟩ := t
  rw [←a1,←b1,←c1] at f g
  have v := Rat.natCast_pos.mpr l
  have d := Rat.ne_of_gt (Rat.mul_pos v v)
  constructor <;> apply timesEq d
  · unfold left;grind
  unfold right;grind

theorem pairLabel {u v : Rat} {d f : Int} (l : 0<s) (e : u*s=a) (g : v*s=b)
    (k : u*v≠0) (r : ∃ t : Int, a=d*t^2) (w : ∃ t : Int, b=f*t^2) :
    Label (u*v) (d*f) := by
  obtain ⟨α,h⟩ := r
  obtain ⟨β,i⟩ := w
  rw [h,Rat.intCast_mul,Rat.intCast_pow] at e
  rw [i,Rat.intCast_mul,Rat.intCast_pow] at g
  have n := Rat.natCast_pos.mpr l
  refine ⟨k,α*β/(s:Rat),timesEq (Rat.ne_of_gt (Rat.mul_pos n n)) ?_⟩
  rw [Rat.intCast_mul,
    show u*v*(s*s:Rat)=(u*s)*(v*s) by grind,e,g,
    show (d:Rat)*f*(α*β/(s:Rat))^2*((s:Rat)*s)=d*f*(α*β/(s:Rat)*s)^2 by grind,
    Rat.div_mul_cancel (by grind)]
  grind
end Curve05
