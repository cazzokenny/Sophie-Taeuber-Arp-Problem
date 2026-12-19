import Plus.BorderSeal
open Poly Poly.Edge Rail20
open Cut20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}
variable {up : Bool}


variable (H : Setup p m s k t ps)
include H

/-- In the right arm, sweep columns from right to left. A bottom clip in
the current column would occupy a triangle of an earlier column. -/
theorem lowerRun {x y : Int} (l : k≤x) (r : x<s) (a : -s≤y) (b : y<0) :
    ∃ q∈ps,alongX q ∧ q.has (below x (x+y+1)) ∧ q.has (above x (x+y)) := by
  have j := short H
  obtain ⟨q,n,h⟩ := fill H (c:=below x (x+y+1))
    (by simp only [Box.has,below,hex];omega) (by simp only [Box.has,below,cap];omega)
  have o := ok H n;have u := bounds H n;have v := h
  simp only [Box.has,below] at v
  by_cases w : alongX q
  · refine ⟨q,n,w,h,?_⟩
    unfold alongX at w;simp only [Box.has,above];omega
  have z : ¬alongZ q := fun d => by have := topBound H n d;omega
  by_cases e : y+1<q.d
  · have f : q.has (above x (x+(y+1))) := by simp only [Box.has,above];omega
    by_cases i : y+1<0
    · obtain ⟨d,m,g,_,t⟩ := lowerRun l r (y:=y+1) (by omega) i
      have := tailUnique H n m f t;subst d;contradiction
    obtain ⟨d,m,g,_,t⟩ := topRun H (y:=0) (by omega) (by omega) l r
    rw [show x+(y+1)=x by omega] at f
    rw [Int.sub_zero] at t
    have := tailUnique H n m f t;subst d;contradiction
  have p : 0<loss q := by
    rcases H.sign q n with g|g
    · rcases (sortBox o).mp g with (h|h)|h <;> try contradiction
      unfold still at h;omega
    exact g
  unfold loss bot tip at p
  unfold Box.ok at o
  have f : q.has (above (q.b-1) (q.b-1+q.c)) := by simp only [Box.has,above];omega
  have progress : x<q.b-1 := by omega
  obtain ⟨d,m,g,_,t⟩ := lowerRun (x:=q.b-1) (y:=q.c) (by omega) (by omega) (by omega) (by omega)
  have := tailUnique H n m f t;subst d;contradiction
termination_by ((s-x).toNat,(-y).toNat)
decreasing_by
  · apply Prod.Lex.right;omega
  · apply Prod.Lex.left;omega

theorem bottomPacked : Packed false s k ps := by
  intro x y l r i j
  simp only [start,Bool.false_eq_true,↓reduceIte] at i j
  obtain ⟨q,n,h,a,_⟩ := lowerRun H l r i (by omega)
  simp only [Box.has,below] at a
  exact seen (q:=q) (teamMem.mpr ⟨n,h⟩) (by simp [lft];omega)
    (by simp [rgt];omega) (by omega) (by omega)

theorem bottomBound (n : q∈ps) (v : alongX q) : k≤q.a ∧ q.d≤0 := by
  have := (sealArm H (bottomPacked H)).2 q n v
  simp [start,lft] at this;omega

end Border19
