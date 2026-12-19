import Plus.TridentRegions
open Poly Poly.Edge HalfNet
namespace Trident
set_option maxHeartbeats 2400000
variable {s a b c : Int} {p : Nat} {x y z : Rat}

theorem tipArea (s a b : Int) :
    (tipBox s a b).area=2*(s+a)*(s+a+b)-(max a 0)^2-(max (a+b) 0)^2 := by
  simp only [Box.area,tipBox,yC,V.z]
  rw [show max (-s) (-s-a)= -s-a+max a 0 by omega,
    show min s (a+b+s)=a+b+s-max (a+b) 0 by omega]
  grind

theorem middleArea (s a b c : Int) :
    (midBox s a b c).area=2*(s-a)*(s+b)-(max (-a) 0)^2-(s-c)^2+(max (-(b+c)) 0)^2 := by
  simp only [Box.area,midBox,Int.max_def,Int.min_def]
  grind

theorem clip (lo : 0<(s:Rat)) (u : x*s=(a:Rat)) :
    max x 0 * s = (↑(max a 0):Rat) := by
  by_cases h : 0≤a
  · have t := Rat.intCast_nonneg.mpr h
    have w : 0≤x := by
      suffices ¬x<0 by grind
      intro j
      have := Rat.mul_lt_mul_of_pos_right j lo;grind
    rw [show max a 0=a by omega, show max x 0=x by grind,u]
  have t : ¬0≤(a:Rat) := fun f => h (Rat.intCast_nonneg.mp f)
  have w : x<0 := by apply Peel.small lo;grind
  rw [show max a 0=0 by omega,show max x 0=0 by grind];simp

theorem scaledTip (lo : 0<(s:Rat)) (u : x*s=(a:Rat)) (v : y*s=(b:Rat)) :
    tip x y*(s*(s:Rat))=((tipBox s a b).area:Rat) := by
  have h := clip lo u
  have j := clip (a:=a+b) (x:=x+y) lo (by rw [Rat.intCast_add];grind)
  rw [tipArea]
  simp only [tip,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_ofNat]
  rw [←h,←j]
  grind

theorem scaledMiddle (lo : 0<(s:Rat)) (u : x*s=(a:Rat)) (v : y*s=(b:Rat)) (w : z*s=(c:Rat)) :
    mid x y z*(s*(s:Rat))=((midBox s a b c).area:Rat) := by
  have h := clip (a:= -a) (x:= -x) lo (by rw [Rat.intCast_neg];grind)
  have j := clip (a:= -(b+c)) (x:= -(y+z)) lo (by rw [Rat.intCast_neg,Rat.intCast_add];grind)
  rw [middleArea]
  simp only [mid,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_ofNat]
  rw [←h,←j]
  grind

theorem toFee {r : Box} (lo : 0<(s:Rat)) (scale : x*(s*(s:Rat))=(r.area:Rat))
    (f : ∃ i,0<i ∧ i<p ∧ Junction.weight s p i r) : properFee p x := by
  obtain ⟨i,h,k,u⟩ := f
  refine ⟨i,h,k,?_⟩
  apply Peel.canc (Rat.mul_pos lo lo)
  unfold Junction.weight at u
  have := congrArg (fun t : Int => (t:Rat)) u
  simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat,Rat.intCast_natCast] at this
  grind

theorem toInside (lo : 0<(s:Rat)) (u : x*s=(a:Rat)) (v : y*s=(b:Rat))
    (h : Junction.inside s a b) : inside x y := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have cv {m n : Int} (k : m<n) := Rat.intCast_lt_intCast.mpr k
  have := cv h₁;have := cv h₂;have := cv h₃;have := cv h₄;have := cv h₅;have := cv h₆
  simp only [Rat.intCast_add,Rat.intCast_neg] at *
  unfold inside
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply Peel.small lo <;> grind
end Trident
