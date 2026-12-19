import Plus.PinnedPole
open Contact hiding side
open Rect
open Split20 Fit20
namespace Pinned19
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {p m n : Nat} {d s k i j a b : Int} {e v : Box} {xs ys zs us vs : List Box}
  {q C D : Poly.Box} {ps : List Poly.Box} {X Y x y h w : Rat}


theorem againstArm (r : p=3*m+2) (l : 3≤m) (hq : Poly.IsPrime (p+2)) (c : Filling p m xs)
    (g : Square m ys) (a : e∈middle p m xs) (b : v∈panels p m ys) : unequal e v := by
  obtain ⟨d,w,rfl⟩ := List.mem_map.mp b
  have y := (polesAtQ r l hq c e a).2
  have z := armRegular r hq g d w
  unfold unequal;rw [(dims _ _ _).1,(dims _ _ _).2]
  rintro (h|h)
  · exact y (z.2.change h.2.symm)
  exact y (z.1.change h.2.symm)

theorem allDistinct (r : p=3*m+2) (l : 3≤m) (hp : Poly.IsPrime p) (hq : Poly.IsPrime (p+2))
    (c : Filling p m xs) (u : Square m us) (v : Square m vs)
    (w : (us++vs).Pairwise (fun e f => e.w≠f.w)) :
    (middle p m xs++(panels p m us++panels p m vs)).Pairwise unequal := by
  refine List.pairwise_append.mpr ⟨middleDistinct r l hq c,panelsDistinct hp r u v w,?_⟩
  intro e a d b
  rcases List.mem_append.mp b with b|b
  · exact againstArm r l hq c u a b
  exact againstArm r l hq c v a b

theorem prescribed (r : p=3*m+2) (l : 3≤m) (u : Scale p d s k) {g : I}
    (f : scaled d (crown p m) g) :
    mid s g=Border19.cap s k (g.b-s) ∧ ¬Poly.Edge.para (mid s g) := by
  obtain ⟨j,h,_,x⟩ := lengths r l
  have z : upper (side p) (amount p) (crown p m) := by
    simp only [upper,crown,Split20.inside,Box.w,Box.h];grind
  have w := upperMeasure u f z
  have a : g.l=0 := Rat.intCast_inj.mp (f.1.trans (Peel.zero d).symm)
  have b : g.r=s+k := Rat.intCast_inj.mp (f.2.1.trans u.outer.symm)
  have t : g.t=s+k := Rat.intCast_inj.mp (f.2.2.2.trans u.outer.symm)
  have y := w.2.2.2
  refine ⟨?_,w.2.1⟩
  simp [northEnd,mid,Border19.cap] at y ⊢
  omega

theorem firstTile (r : p=3*m+2) (l : 3≤m) (u : Scale p d s k)
    (h : clear d (middle p m xs++(ys++zs))) :
    ∃ t ps,layout s k d ys zs (middle p m xs)=Border19.tiles s k t ps ∧
      ¬Poly.Edge.para (Border19.cap s k t) := by
  have z := prescribed r l u (h (crown p m) (by simp [middle]))
  refine ⟨(grid d (crown p m)).b-s,paint d (mid s) (xs.map (turn (side p))) ++
    (paint d (arm s k true) ys++paint d (arm s k false) zs),?_,z.1 ▸ z.2⟩
  simp only [layout,paint,middle,List.map_cons,List.cons_append,Border19.tiles,z.1]

end Pinned19
