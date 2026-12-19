import Plus.TransferSteps
open Contact hiding side cost
open Rect Two20
namespace Transfer19
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n j : Nat} {x y z a b h w : Rat}
  {xs ys zs us vs : List Box} {e v : Box}


def Different (xs : List Box) := xs.Pairwise (fun u v => u.w≠v.w)
def Narrow (xs : List Box) := ∀ e∈xs,e.w<1 ∧ e.h<1

structure Patch (a x y b : Rat) (n : Nat) (xs : List Box) : Prop where
  size : xs.length=n
  fit : ∀ e∈xs,Split20.inside x y e ∧ e.w*e.h=a ∧ e.w<b ∧ e.h<b
  fill : Fit20.cover xs x y

def bound (x y : Rat) := if x<y then y else y+1

def Two (a x y : Rat) (n : Nat) (xs ys : List Box) :=
  Patch a x y (bound x y) n xs ∧ Patch a y x (bound x y) n ys ∧ Different (xs++ys)

def scale (x y : Rat) (e : Box) : Box := ⟨x*e.l,x*e.r,y*e.b,y*e.t⟩
theorem widths (x y : Rat) (e : Box) : (scale x y e).w=x*e.w ∧ (scale x y e).h=y*e.h := by
  simp only [scale,Box.w,Box.h];grind

theorem scaleTotal (x y : Rat) (xs : List Box) (f g : Rat → Rat) :
    total (xs.map (scale x y)) (weight f g) =
    total xs (weight (fun u => f (x*u)) (fun u => g (y*u))) := by
  induction xs with
  | nil => rfl
  | cons d xs ih => rw [List.map_cons,cons,cons,ih];rfl

theorem scales (u : Square n xs) (w : Narrow xs) (p1 : 0<x) (p2 : 0<y)
    (z : x≤b) (t : y≤b) (r : x*y=n*a) : Patch a x y b n (xs.map (scale x y)) := by
  refine ⟨by rw [List.length_map,u.size],?_,?_⟩
  · intro d h
    obtain ⟨e,j,rfl⟩ := List.mem_map.mp h
    have q := u.correct _ j;unfold Box.ok at q
    have v := u.unit _ j
    have h₁ := Rat.mul_lt_mul_of_pos_left (w e j).1 p1
    have h₂ := Rat.mul_lt_mul_of_pos_left (w e j).2 p2
    rw [(widths _ _ _).1,(widths _ _ _).2]
    refine ⟨?_,?_,by grind,by grind⟩
    · have := Rat.mul_nonneg (Rat.le_of_lt p1) q.1
      have := Rat.mul_lt_mul_of_pos_left q.2.1 p1
      have := Rat.mul_le_mul_of_nonneg_left q.2.2.1 (Rat.le_of_lt p1)
      have := Rat.mul_nonneg (Rat.le_of_lt p2) q.2.2.2.1
      have := Rat.mul_lt_mul_of_pos_left q.2.2.2.2.1 p2
      have := Rat.mul_le_mul_of_nonneg_left q.2.2.2.2.2 (Rat.le_of_lt p2)
      simp only [Split20.inside,scale];grind
    calc
      _ = x*y*(e.w*e.h) := by grind
      _ = a*((n:Rat)*e.w*e.h) := by rw [r];grind
      _ = _ := by rw [v];grind
  intro f g;rw [scaleTotal,integration u.pack];simp

theorem scaleDiff (d : Different xs) (l : 0<x) (y : Rat) : Different (xs.map (scale x y)) := by
  rw [Different,List.pairwise_map]
  apply d.imp
  intro e t h j
  rw [(widths _ _ _).1,(widths _ _ _).1] at j
  exact h (Two20.mulCancel (k:=x) (by grind) (by grind))

theorem insert (hp : Large p) (u : Square n xs) (d : Different xs) (w : Narrow xs)
    (l : n≤p) (i : Phase p n x y) (b : Split20.State a x y n) :
    Two a x y n (xs.map (scale x y)) (xs.map (scale y x)) := by
  have x0 := b.pos;have h := b.order;have y0 : 0<y := by grind
  have p1 : x≤bound x y := by unfold bound;split <;> grind
  have p2 : y≤bound x y := by unfold bound;split <;> grind
  refine ⟨scales u w x0 y0 p1 p2 b.product,scales u w y0 x0 p2 p1
    ((Rat.mul_comm _ _).trans b.product),List.pairwise_append.mpr ⟨scaleDiff d x0 _,scaleDiff d y0 _,?_⟩⟩
  intro e v t r
  obtain ⟨q,f,rfl⟩ := List.mem_map.mp v
  obtain ⟨s,g,rfl⟩ := List.mem_map.mp r
  rw [(widths _ _ _).1,(widths _ _ _).1]
  exact baseDistinct hp u l i y0 f g

end Transfer19
