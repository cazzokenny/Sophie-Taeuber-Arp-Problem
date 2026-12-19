import Plus.RectProduct
open Contact Poly Peel
namespace Rect
set_option maxHeartbeats 900000
def equal (M : Nat) (ts : List Box) := ∀ e∈ts, (M:Rat)*e.w*e.h=1
def corner (u v : Rat) : Box := ⟨0,u,0,v⟩
structure Notch (M m : Nat) (u v : Rat) (ts : List Box) : Prop where
  positive : 0<m
  smaller : m<M
  size : m+ts.length=M
  first : 0<u ∧ u<1
  second : 0<v ∧ v<1
  ratio : (M:Rat)*u*v=m
  correct : valid ts
  unit : equal M ts
  pack : covers (corner u v::ts)

structure Square (n : Nat) (ts : List Box) : Prop where
  lower : 3≤n
  size : ts.length=n
  correct : valid ts
  unit : equal n ts
  pack : covers ts

variable {M n m q : Nat} {u v s : Rat} {ts : List Box}
theorem flipValid (w : valid ts) : valid (ts.map Box.flip) := by
  intro p h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  have := w _ ha
  simp only [Box.ok,Box.flip] at *;grind
theorem flipEqual (w : equal M ts) : equal M (ts.map Box.flip) := by
  intro p h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  have := w _ ha
  simp only [Box.w,Box.h,Box.flip] at *;grind
theorem flipCover (w : covers ts) : covers (ts.map Box.flip) := by
  intro x y
  have f (g : Box → Rat) : total (ts.map Box.flip) g=total ts (fun p => g p.flip) := by
    simp [total,Function.comp_def]
  unfold mass;rw [f]
  have e : (fun p => weight (step x) (step y) p.flip) = weight (step y) (step x) := by
    funext p;unfold weight;dsimp only [Box.flip];grind
  rw [e,integration w];grind

theorem Notch.flip (h : Notch M m u v ts) : Notch M m v u (ts.map Box.flip) :=
  ⟨h.positive,h.smaller,by rw [List.length_map,h.size],h.second,h.first,by have := h.ratio;grind,
   flipValid h.correct,flipEqual h.unit,flipCover h.pack⟩
theorem Square.flip (h : Square n ts) : Square n (ts.map Box.flip) :=
  ⟨h.lower,by rw [List.length_map,h.size],flipValid h.correct,flipEqual h.unit,flipCover h.pack⟩

theorem byArea (v : valid ts) (w : equal M ts) (f : Rat → Rat) :
    total ts (cost f)=M*total ts (weight f id) := by
  rw [←times]
  apply sumEq
  intro e he
  have a := w _ he
  have b : (M:Rat)*e.h=e.w⁻¹ := by
    calc
      _ = (M:Rat)*e.h*(e.w*e.w⁻¹) := by rw [Rat.mul_inv_cancel _ (Box.nz (v _ he))];grind
      _ = ((M:Rat)*e.w*e.h)*e.w⁻¹ := by grind
      _ = _ := by rw [a];grind
  unfold cost weight;dsimp only [id];rw [←b];unfold Box.h;grind
theorem Square.flux (h : Square n ts) (f : Rat → Rat) :
    total ts (cost f)=n*(f 1-f 0) := by
  rw [byArea h.correct h.unit,integration h.pack];dsimp only [id];grind

theorem Notch.flux (h : Notch M m u v ts) (f : Rat → Rat) :
    total ts (cost f)=M*(f 1-f 0)-M*(f u-f 0)*v := by
  rw [byArea h.correct h.unit]
  have e := integration h.pack f id
  rw [cons] at e;dsimp only [weight,corner,id] at e
  have z : total ts (weight f id)=f 1-f 0-(f u-f 0)*v := by
    grind
  rw [z];grind

theorem Notch.test (h : Notch M m u v ts) (q : Nat) :
    rules q m 0 u ts false := by
  intro s nz fit out
  have a := h.positive
  refine ⟨by omega, by simp,0,inside.center _ _ _,?_⟩
  have e : ¬inside q 0 s 1 := by
    intro z;exact out (O.change z (by grind))
  have f : inside q 0 s u := O.change fit (by grind)
  rw [h.flux];unfold window
  rw [if_neg e,if_pos f,if_pos (inside.center _ _ _)]
  have := h.ratio;grind

theorem Notch.upper (h : Notch M m u v ts) (p : IsPrime q) :
    small q (product false m ts.length:Rat) u :=
  limit p h.correct (h.test q) (by have := h.first;grind)
#print axioms Notch.upper
end Rect
