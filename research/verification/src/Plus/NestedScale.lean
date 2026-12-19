import Plus.NestedCells
open Poly Peel
namespace Junction.Inner
set_option maxHeartbeats 1800000
theorem scaleClip {x : Rat} {u s : Int} (h : 0<s) (e : (u:Rat)=x*s) :
    (↑(max u 0 : Int):Rat)=max x 0*s := by
  have p := castPos h
  by_cases w : 0≤x
  · have g : 0≤u := Rat.intCast_le_intCast.mp
      (by have := Rat.mul_nonneg w (Rat.le_of_lt p);grind)
    rw [show max u 0=u by omega,show max x 0=x by grind,e]
  · have g : u≤0 := Rat.intCast_le_intCast.mp
      (by have := Rat.mul_lt_mul_of_pos_right (show x<0 by grind) p;grind)
    rw [show max u 0=0 by omega,show max x 0=0 by grind];grind

variable {s c u v : Int} {p m i j : Nat} {x y : Rat}
theorem westScale (hs : 0<s) (hu : (u:Rat)=(x-1)*s) (hv : (v:Rat)=y*s)
    (w : weight s p j (base s u v)) :
    6*j=p*(2*x*(x+y)-(max (x-1) 0)^2-(max (x+y-1) 0)^2) := by
  unfold weight at w;rw [(areas s 0 u v).2] at w
  have r := congrArg (fun a : Int => (a:Rat)) w
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_pow,Rat.intCast_add,Rat.intCast_natCast,Rat.intCast_ofNat] at r
  have t := scaleClip (x:=x+y-1) (u:=u+v) hs (by rw [Rat.intCast_add,hu,hv];grind)
  rw [scaleClip hs hu,t] at r
  have z := castPos hs
  apply canc (Rat.mul_pos z z)
  grind

theorem topScale (hs : 0<s) (hu : (u:Rat)=(x-1)*s) (hv : (v:Rat)=y*s)
    (hc : (p:Rat)*c=(p-3*m)*s)
    (w : weight s p i (top s c u v)) :
    6*i=2*(2*p-3*m-p*(x+y))*(1-y)-p*(max (1-(x+y)) 0)^2 := by
  unfold weight at w;rw [(areas s c u v).1] at w
  have r := congrArg (fun a : Int => (a:Rat)) w
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_pow,Rat.intCast_natCast,Rat.intCast_ofNat] at r
  have t := scaleClip (x:=1-(x+y)) (u:=-(u+v)) hs (by
    rw [Rat.intCast_neg,Rat.intCast_add,hu,hv];grind)
  rw [t] at r
  have z := castPos hs
  have a := congrArg (fun b : Rat => b*((s:Rat)-v)) hc;dsimp only at a
  apply canc (Rat.mul_pos z z)
  grind
end Junction.Inner
