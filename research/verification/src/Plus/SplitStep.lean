import Plus.RectPublish
import Plus.PivotFrame
open Contact Peel Rect Rect.Slope
namespace Split20
set_option maxHeartbeats 1800000
variable {x y z a w h : Rat} {xs ys : List Box} {n m : Nat}

/-- x is the next spanning length. Area is a per strip. The strict
inequality survives a cut and transposition, also on the first step. -/
structure State (a x y : Rat) (n : Nat) : Prop where
  area : 0<a
  pos : 0<x
  order : x≤y
  bound : x*(y-x)<a
  product : x*y=(n:Rat)*a

theorem State.next (s : State a x y (n+2)) :
    ∃ z,0<z ∧ z<x ∧ x*(y-z)=a ∧ State a z x (n+1) := by
  obtain ⟨p,b,c,d,e⟩ := s
  let z := y-a/x
  have t : x*(y-z)=a := by
    rw [show y-z=a/x by unfold z;grind,Rat.mul_comm,Rat.div_mul_cancel (by grind)]
  rw [Rat.natCast_add,show ((2:Nat):Rat)=2 by decide] at e
  have f : z*x=((n+1:Nat):Rat)*a := by
    rw [Rat.natCast_add,show ((1:Nat):Rat)=1 by decide];grind
  have g := Rat.mul_pos (Rat.natCast_pos.mpr (show 0<n+1 by omega)) p
  have l : 0<z := Rat.lt_of_mul_lt_mul_right (by rw [f,Rat.zero_mul];exact g) (by grind : 0≤x)
  have i : z<x := Rat.lt_of_mul_lt_mul_right (by grind) (by grind : 0≤x)
  have o := Rat.mul_lt_mul_of_pos_right i (show 0<x-z by grind)
  have r := Rat.mul_le_mul_of_nonneg_left (show x-z≤y-z by grind) (show 0≤x by grind)
  exact ⟨z,l,i,t,⟨p,l,by grind,by grind,f⟩⟩

/-- Extract the terminal double strip when two tiles remain. -/
theorem State.last (s : State a x y 2) :
    ∃ z,0<z ∧ z<x ∧ y-z=z ∧ x*z=a := by
  obtain ⟨z,l,i,t,r⟩ := s.next (n:=0)
  have f := r.product
  rw [show ((0+1:Nat):Rat)=1 by decide] at f
  have p := s.pos
  exact ⟨z,l,i,Two20.mulCancel (show x≠0 by grind) (by grind),by grind⟩

theorem stepSmaller (l : 0<x) (d : z<x)
    (s : x*(y-z)=a) {u v : Rat} (h : u≤z) (b : 0<v) (p : u*v=a) : y-z<v := by
  have i := Rat.mul_lt_mul_of_pos_right (show u<x by grind) b
  exact Rat.lt_of_mul_lt_mul_right (by grind) (by grind : 0≤x)

theorem flipped (h : ∀ f g, total xs (weight f g)=(f z-f 0)*(g x-g 0)) (f g : Rat → Rat) :
    total (xs.map Box.flip) (weight f g)=(f x-f 0)*(g z-g 0) := by
  have t : total (xs.map Box.flip) (weight f g)=total xs (weight g f) := by
    simp only [total,List.map_map];apply congrArg List.sum
    apply List.map_congr_left;intro e _
    simp only [Function.comp_apply,Box.flip,weight];grind
  rw [t,h];grind
end Split20
