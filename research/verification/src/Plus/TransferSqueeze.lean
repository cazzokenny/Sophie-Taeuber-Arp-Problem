import Plus.TransferTemplate
open Contact hiding side cost
open Rect Two20
namespace Transfer19
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n j : Nat} {x y z a b h w : Rat}
  {xs ys zs us vs : List Box} {e v : Box}


theorem countCell (g : valid xs) (x y : Rat) :
    0≤total xs (weight (step x) (step y)) ∧
    (∀ e∈xs,e.l≤x → x<e.r → e.b≤y → y<e.t → 1≤total xs (weight (step x) (step y))) := by
  induction xs with
  | nil => simp [nil];decide
  | cons d l ih =>
    unfold valid at g;rw [List.forall_mem_cons] at g
    obtain ⟨a,b⟩ := ih g.2
    rw [cons,Rect.indicator x y g.1,List.forall_mem_cons]
    split <;> grind

theorem apart (g : Template n (e::xs)) (i : e.w=1) (v₁ : v∈xs) :
    v.t≤e.b ∨ e.t≤v.b := by
  have a := g.ok e (by simp);have b := g.ok v (by simp [v₁])
  have h : valid xs := fun d j => g.ok _ (List.mem_cons_of_mem _ j)
  have y (w : Rat) (le : e.b≤w) (lt : w<e.t) (lb : v.b≤w) (ht : w<v.t) : False := by
    have f := g.fill (step v.l) (step w)
    have j := (countCell h v.l w).2 v v₁ (by grind) b.2.1 lb ht
    rw [cons,Rect.indicator _ _ a] at f
    unfold Box.ok at a b;unfold Box.w at i
    rw [if_pos (by grind)] at f
    simp only [step,if_neg (by grind : ¬1≤v.l),if_pos b.1,
      if_neg (by grind : ¬(1:Rat)≤w),if_pos (by grind : (0:Rat)≤w)] at f
    grind
  unfold Box.ok at a b
  by_cases k : e.b≤v.b
  · right;apply Classical.byContradiction;intro t;exact y v.b k (by grind) (by grind) (by grind)
  left;apply Classical.byContradiction;intro t;exact y e.b (by grind) (by grind) (by grind) (by grind)

def squeeze (e : Box) (a y : Rat) := if y≤e.b then y*a else (y-e.h)*a
def shift (e : Box) (a : Rat) (v : Box) := Box.mk v.l v.r (squeeze e a v.b) (squeeze e a v.t)

theorem boundary (o : e.ok) (z : (1-e.h)*a=1) :
    squeeze e a 0=0 ∧ squeeze e a 1=1 ∧ squeeze e a e.b=squeeze e a e.t := by
  unfold Box.ok at o
  simp only [squeeze,if_pos o.2.2.2.1,if_neg (by grind : ¬(1:Rat)≤e.b),
    if_neg (by grind : ¬e.t≤e.b),z,if_pos (show e.b≤e.b by grind)]
  unfold Box.h;grind

theorem squeezeTile (o : e.ok) (b : v.ok) (p : 0<a) (z : (1-e.h)*a=1)
    (h : v.t≤e.b ∨ e.t≤v.b) :
    (shift e a v).ok ∧ (shift e a v).h=v.h*a := by
  unfold Box.ok at o b
  have i := Rat.mul_lt_mul_of_pos_right b.2.2.2.2.1 p
  rcases h with h|h
  · have := Rat.mul_nonneg b.2.2.2.1 (by grind : 0≤a)
    have := Rat.mul_le_mul_of_nonneg_right (show v.t≤1-e.h by unfold Box.h;grind)
      (show 0≤a by grind)
    simp only [shift,Box.ok,Box.h,squeeze,if_pos h,if_pos (show v.b≤e.b by grind)]
    grind
  have := Rat.mul_nonneg (show 0≤v.b-e.h by unfold Box.h;grind) (by grind : 0≤a)
  have := Rat.mul_le_mul_of_nonneg_right (show v.t-e.h≤1-e.h by grind) (show 0≤a by grind)
  simp only [shift,Box.ok,squeeze,if_neg (show ¬v.b≤e.b by grind),
    if_neg (show ¬v.t≤e.b by grind)]
  unfold Box.h at *;grind

end Transfer19
