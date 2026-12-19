import Plus.StepExamples
open Poly Peel
namespace Guill05
set_option maxHeartbeats 2000000
variable {x y z D : Rat}

structure Triple (D x y z : Rat) : Prop where
  fx : 0<x
  fy : 0<y
  fz : 0<z
  first : y^2-x^2=D
  second : z^2-y^2=D

theorem less (x1 : 0<x) (y1 : 0<y) (h : x^2<y^2) : x<y :=
  Peel.small (show 0<x+y by grind) (by grind)

theorem Triple.order (d : 0<D) (e : Triple D x y z) : x<y ∧ y<z := by
  have := e.first;have := e.second
  exact ⟨less e.fx e.fy (by grind),less e.fy e.fz (by grind)⟩

theorem Triple.nonuniform (d : 0<D) (e : Triple D x y z) : z-y≠y-x := by
  have a := (e.order d).1
  have h := e.first;have k := e.second
  intro m
  have n : z=y+(y-x) := by grind
  rw [n] at k
  have := Rat.mul_pos (show 0<y-x by grind) (show 0<y-x by grind)
  grind

theorem doubleId (x D : Rat) :
    (((x^2+D)^2+D^2)^2-(2*D^2-x^4)^2=4*x^2*(x^2+D)*(x^2+2*D)*D) ∧
    (((x^2+2*D)^2-2*D^2)^2-((x^2+D)^2+D^2)^2=4*x^2*(x^2+D)*(x^2+2*D)*D) := by
  constructor <;> grind

theorem Triple.double (d : 0<D) (e : Triple D x y z) (l : 3*x≤z) :
    ∃ a b c : Rat, Triple D a b c ∧ c<3*a := by
  have a := e.fx;have b := e.fy;have c := e.fz
  have h := e.first;have k := e.second
  have u := Rat.mul_nonneg (show 0≤z-3*x by grind) (show 0≤z+3*x by grind)
  have xx : 0<x^2 := by have := Rat.mul_pos a a;grind
  have v := Rat.mul_nonneg (show 0≤D-4*x^2 by grind) (Rat.le_of_lt d)
  have t := Rat.mul_nonneg (show 0≤D-4*x^2 by grind) (Rat.le_of_lt xx)
  have p := Rat.mul_pos d d
  have q := Rat.mul_pos xx d
  have r := Rat.mul_pos xx xx
  let m := 2*x*y*z
  have m1 : 0<m := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat)<2) a) b) c
  let X := 2*D^2-x^4
  let Y := (x^2+D)^2+D^2
  let Z := (x^2+2*D)^2-2*D^2
  have Xp : 0<X := by unfold X;grind
  have Yp : 0<Y := by unfold Y;grind
  have Zp : 0<Z := by unfold Z;grind
  have h1 : Z<3*X := by unfold Z X;grind
  have eq : 4*x^2*(x^2+D)*(x^2+2*D)*D=m^2*D := by
    rw [show x^2+D=y^2 by grind,show x^2+2*D=z^2 by grind];unfold m;grind
  have change (a b : Rat) (e : b^2-a^2=4*x^2*(x^2+D)*(x^2+2*D)*D) :
      (b/m)^2-(a/m)^2=D := by
    have i := Rat.div_mul_cancel (a:=a) (show m≠0 by grind)
    have j := Rat.div_mul_cancel (a:=b) (show m≠0 by grind)
    apply canc (Rat.mul_pos m1 m1)
    rw [show ((b/m)^2-(a/m)^2)*(m*m)=(b/m*m)^2-(a/m*m)^2 by grind,i,j,e,eq]
    grind
  have divpos (a : Rat) (e : 0<a) : 0<a/m := by
    rw [Rat.div_def];exact Rat.mul_pos e (Rat.inv_pos.mpr m1)
  exact ⟨X/m,Y/m,Z/m,⟨divpos X Xp,divpos Y Yp,divpos Z Zp,
    change X Y (doubleId x D).1,change Y Z (doubleId x D).2⟩,
    by rw [Rat.div_def,Rat.div_def,←Rat.mul_assoc];exact Rat.mul_lt_mul_of_pos_right h1 (Rat.inv_pos.mpr m1)⟩

theorem Triple.prepare (d : 0<D) (e : Triple D x y z) :
    ∃ a b c : Rat, Triple D a b c ∧ (c-a)^2<D := by
  suffices ∃ a b c : Rat, Triple D a b c ∧ c<3*a by
    obtain ⟨a,b,c,h,l⟩ := this
    have g := h.order d
    have := Rat.mul_pos (show 0<c-a by grind) (show 0<3*a-c by grind)
    exact ⟨a,b,c,h,by have := h.first;have := h.second;grind⟩
  by_cases t : z<3*x
  · exact ⟨x,y,z,e,t⟩
  exact e.double d (by grind)
end Guill05
