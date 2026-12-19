import Plus.RectSector
open Poly Peel Contact
namespace Rect.Slope
set_option maxHeartbeats 900000
/-- One repeated ordered shape, occurring at the end. w and h specify
the dimensions of those two actual boxes. -/
inductive LastPair (w h : Rat) : List Box → Prop
  | base (e d : Box) (r : shape e=(w,h)) (s : shape d=(w,h)) : LastPair w h [e,d]
  | add (e : Box) {xs} (a : ∀ d∈xs, shape d≠shape e) (b : LastPair w h xs) : LastPair w h (e::xs)

variable {x y w h : Rat} {xs : List Box} {n : Nat}
theorem LastPair.flip (l : LastPair w h xs) : LastPair h w (xs.map Box.flip) := by
  have symm (t : Box) : shape t.flip=(shape t).swap := rfl
  induction l with
  | base e d r s => exact .base _ _ (by rw [symm,r];rfl) (by rw [symm,s];rfl)
  | add e a _ ih =>
    apply LastPair.add _ _ ih
    intro t ht
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
    rw [symm,symm];intro b
    exact a _ hd (congrArg Prod.swap b)

theorem LastPair.seen (l : LastPair w h xs) :
    ∃ e∈xs, shape e=(w,h) ∧ twice xs e := by
  induction l with
  | base e d r s =>
    refine ⟨e,by simp,r,?_⟩
    unfold twice;simp only [List.map_cons,List.map_nil,r,s];exact List.Sublist.refl _
  | add t _ _ ih =>
    obtain ⟨e,a,b,c⟩ := ih
    exact ⟨e,by simp [a],b,List.Sublist.cons _ c⟩

structure Built (x y : Rat) (n : Nat) (xs : List Box) : Prop where
  len : xs.length=n+1
  good : ∀ e∈xs, 0≤e.l ∧ e.l<e.r ∧ e.r≤x ∧ 0≤e.b ∧ e.b<e.t ∧ e.t≤y ∧ e.w*e.h=1
  fill : ∀ f g, total xs (weight f g)=(f x-f 0)*(g y-g 0)
  pair : ∃ w h, LastPair w h xs ∧
    (n%2=0 → w=x*terminal n) ∧ (n%2=1 → h=y*terminal n)
  short : ∀ e∈xs,e.w<x

theorem swapped (z : Built x y n xs) (f g : Rat → Rat) :
    total (xs.map Box.flip) (weight f g)=(f y-f 0)*(g x-g 0) := by
  have t : total (xs.map Box.flip) (weight f g) = total xs (weight g f) := by
    simp only [total,List.map_map];apply congrArg List.sum
    apply List.map_congr_left;intro e _
    simp only [Function.comp_apply,Box.flip,weight];grind
  rw [t,z.fill];grind

theorem bisect (a : 0<x) (b : 0<y) (d : x*y=2) : ∃ xs, Built x y 1 xs := by
  let z := x/2
  have m : z*2=x := Rat.div_mul_cancel (by decide)
  have u : z*y=1 := by
    have t : z*y*2=x*y := by rw [show z*y*2=z*2*y by grind,m]
    grind
  let e : Box := ⟨z,x,0,y⟩
  let t : Box := ⟨0,z,0,y⟩
  refine ⟨[e,t],rfl,?_,?_,⟨z,y,.base e t ?_ ?_,?_,?_⟩,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> simp only [e,t,Box.w,Box.h] <;> grind
  · intro f g;simp only [e,t,cons,nil,weight];grind
  · simp only [shape,e,Box.w,Box.h,Prod.mk.injEq];grind
  · simp only [shape,t,Box.w,Box.h,Prod.mk.injEq];grind
  · omega
  · intro _;rw [show terminal 1=1 by decide +kernel];grind
  · intro r hr;simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> simp only [e,t,Box.w] <;> grind

theorem shrink (_a : 0<x) (b : 0<y) (n : Nat) (d : x*y=↑(n+2:Nat)) :
    ∃ z, 0<z ∧ z<x ∧ z*y=↑(n+1:Nat) ∧ z=x*(↑(n+1:Nat)*(↑(n+2:Nat):Rat)⁻¹) := by
  let z := ↑(n+1:Nat)/y
  have e : z*y=↑(n+1:Nat) := Rat.div_mul_cancel (by grind)
  have f := Rat.natCast_pos.mpr (show 0<n+1 by omega)
  have g := Rat.natCast_pos.mpr (show 0<n+2 by omega)
  refine ⟨z,Peel.small b (by rw [e];grind),Peel.small b (by rw [e,d];exact Rat.natCast_lt_natCast.mpr (by omega)),e,?_⟩
  have h : z*↑(n+2:Nat)=x*↑(n+1:Nat) := by rw [←e,←d];grind
  apply canc g
  rw [h,Rat.mul_assoc x,Rat.mul_assoc _ _ (↑(n+2:Nat):Rat),Rat.inv_mul_cancel _ (by grind)];grind
end Rect.Slope
