import Plus.RectDiagonal
open Contact Poly Peel
namespace Rect.Census
set_option maxHeartbeats 1900000
variable {d s t u v : Rat} {ts : List Box} {ss : List Skew}

/-- T and G in the unit frame. At a seam take the value reached by
increasing both coordinates by a sufficiently small positive amount. -/
def trapezoid (d s t v x y : Rat) : Rat :=
  if 0≤x ∧ x<s ∧ 0≤y ∧ y<v ∧ x+d*y<s+d*t then 1 else 0
def pentagon (d s t u v x y : Rat) : Rat :=
  if (0≤x ∧ x<s ∧ 0≤y ∧ y<v ∧ s+d*t≤x+d*y) ∨
     (s≤x ∧ x<u ∧ t≤y ∧ y<v) then 1 else 0
def cap (s t u v : Rat) : Box := ⟨s,u,t,v⟩

theorem partition (d x y : Rat) (a : 0<s ∧ s<u ∧ u<1) (b : 0<t ∧ t<v ∧ v<1) :
    trapezoid d s t v x y + pentagon d s t u v x y =
    weight (step x) (step y) (corner s v)+weight (step x) (step y) (cap s t u v) := by
  rw [indicator _ _ (show (corner s v).ok by unfold Box.ok corner;grind),
      indicator _ _ (show (cap s t u v).ok by unfold Box.ok cap;grind)]
  unfold trapezoid pentagon;dsimp only [corner,cap];grind

structure Retile (d s t u v : Rat) (ts : List Box) (ss : List Skew) : Prop where
  slope : 0<d
  size : ts.length+ss.length=137
  good : valid ts
  units : equal 139 ts
  skew : ∀ i∈ss,i.ok
  cover : ∀ x y, trapezoid d s t v x y + pentagon d s t u v x y +
    total ts (weight (step x) (step y))+total ss (hit d x y) =
      (step x 1-step x 0)*(step y 1-step y 0)

theorem reduce (a : 0<s ∧ s<u ∧ u<1) (b : 0<t ∧ t<v ∧ v<1)
    (m : 139*u*v=3) (j : 139*(u-s)*t=1) (h : Retile d s t u v ts ss) :
    ss=[] ∧ Fixed u v s t ts := by
  have c : tiling d (corner s v::cap s t u v::ts) ss := by
    intro x y;unfold mass;rw [cons,cons]
    have f := h.cover x y
    rw [partition d x y a b] at f;grind
  have r := flat h.slope h.skew c
  refine ⟨r,a,b,?_,m,j,h.good,h.units,?_⟩
  · have z := h.size;rw [r] at z;simpa using z
  · have w : covers (corner s v::cap s t u v::ts) := by
      intro x y;have i := c x y;rw [r,nil] at i;grind
    intro f g
    have l := integration w f g;rw [cons,cons] at l
    dsimp only [weight,corner,cap] at l
    grind
#print axioms reduce
end Rect.Census
