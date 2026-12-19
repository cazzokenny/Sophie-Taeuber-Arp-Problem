import Plus.PinnedMiddle
open Contact hiding side
open Rect
open Split20 Fit20
namespace Pinned19
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {p m n : Nat} {d s k i j a b : Int} {e v : Box} {xs ys zs us vs : List Box}
  {q C D : Poly.Box} {ps : List Poly.Box} {X Y x y h w : Rat}


open Two20
theorem startPole (r : p=3*m+2) (l : 3≤m) (hq : Poly.IsPrime (p+2)) :
    ¬O (p+2) (wide p m) := by
  have j := (lengths r l).2.2.1
  have a : O (p+2) (side p) := by
    unfold side;exact (O.natural _ p).add (by simpa using O.natural (p+2) 2)
  exact fun u => firstPole r l hq (n:=1) (by decide) (by omega) ((a.sub u).change j)

/-- The residual block has m+1 units. Only the suffix has the size
hypothesis in Column.orient, so the first cut is handled separately. -/
theorem extendPole (r : p=3*m+2) (l : 3≤m) (hq : Poly.IsPrime (p+2))
    (g : Column (amount p) 2 n x y xs) (j : n=m+1) (k : ¬O (p+2) x) :
    ∀ e∈xs,¬O (p+2) e.w ∧ tiny (p+2) e.h := by
  have u : Large (p+2) := ⟨hq,by omega⟩
  have a := (amountUnit r l hq).1
  cases g with
  | cap => omega
  | @cut X Y Z N L h t f tail =>
    have b : O (p+2) 2 := by simpa using O.natural (p+2) 2
    have t1 : tiny (p+2) Z := keepPole u k (by rw [Rat.mul_comm,tail.product])
      (((O.natural _ N).mul a).add b)
    have t2 := (tail.orient r l hq (by omega)).2 t1
    intro e c
    rcases List.mem_cons.mp c with rfl|c
    · simp only [Box.w,Box.h,show x-0=x by grind];exact ⟨k,keepPole u k f a⟩
    obtain ⟨d,cd,rfl⟩ := List.mem_map.mp c
    exact (t2 d cd).symm

theorem polesAtQ (r : p=3*m+2) (l : 3≤m) (hq : Poly.IsPrime (p+2))
    (c : Filling p m xs) :
    ∀ e∈middle p m xs,O (p+2) e.w ∧ ¬O (p+2) e.h := by
  intro e n
  rcases List.mem_cons.mp n with rfl|n
  · have j := (lengths r l).2.2.1
    simp only [crown,Box.w,Box.h,show side p-0=side p by grind,j]
    exact ⟨(O.natural _ p).add (by simpa using O.natural (p+2) 2),
      firstPole r l hq (by decide) (by omega)⟩
  obtain ⟨d,i,rfl⟩ := List.mem_map.mp n
  have z := extendPole r l hq c rfl (startPole r l hq) d i
  exact ⟨z.2.reg.change (by simp only [turn,Box.h,Box.w];grind),z.1⟩

theorem separateCrown (_r : p=3*m+2) (l : 3≤m) (c : Filling p m xs) :
    (middle p m xs).Pairwise (fun e d => e.w≠d.w ∨ e.h≠d.h) := by
  unfold Filling at c
  rw [middle,List.pairwise_cons,List.pairwise_map]
  constructor
  · intro d n
    obtain ⟨d,j,rfl⟩ := List.mem_map.mp n
    have i := (c.boxes.2 d j).2.2 (by omega)
    left;simp only [crown,Box.w,Box.h,turn] at i ⊢;grind
  apply (c.distinct (by decide)).imp
  intro a b v
  simp only [Box.w,Box.h,turn] at v ⊢;grind

theorem middleDistinct (r : p=3*m+2) (l : 3≤m) (hq : Poly.IsPrime (p+2)) (c : Filling p m xs) :
    (middle p m xs).Pairwise unequal := by
  apply List.Pairwise.imp_of_mem _ (separateCrown r l c)
  intro e d u v j h
  rcases h with h|h
  · exact False.elim (by grind)
  exact (polesAtQ r l hq c e u).2 ((polesAtQ r l hq c d v).1.change h.2.symm)

end Pinned19
