import Plus.PinnedLayout
open Contact hiding side
open Rect
open Split20 Fit20
namespace Pinned19
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {p m n : Nat} {d s k i j a b : Int} {e v : Box} {xs ys zs us vs : List Box}
  {q C D : Poly.Box} {ps : List Poly.Box} {X Y x y h w : Rat}


open Border19
open Poly.Edge
theorem reverseDirection (hp : Poly.IsPrime p) (hq : Poly.IsPrime (p+2))
    (r : p=3*m+2) (l : 3≤m) (h : Join20.Squares m) : PairPerfect p m := by
  obtain ⟨us,vs,u,v,w⟩ := h
  obtain ⟨xs,c⟩ := existsFilling r l
  obtain ⟨d,hd,g⟩ := (clearAll (middle p m xs++(panels p m us++panels p m vs))).some
  have U := make hd (show 2<p by omega)
  obtain ⟨a,b,f⟩ := Fit20.assemble U r (enlarge r u) (enlarge r v) (frame r l c) g
  have z := perfect (by omega) a (f.distinct (allDistinct r l hp hq c u v w))
  obtain ⟨t,ps,eq,ex⟩ := firstTile r l U g
  rw [eq] at a b z
  obtain ⟨C,D,e,_⟩ := b
  have E : exceptions ps=[D] := by
    rw [show exceptions (tiles ((p:Int)*d) (2*d) t ps)=
        cap ((p:Int)*d) (2*d) t::exceptions ps by simp [exceptions,tiles,ex],
      List.cons.injEq] at e
    exact e.2
  refine ⟨_,_,_,_,D,z,⟨a,by omega,.inr r,?_⟩,E⟩
  rw [show (p:Int)=3*(m:Int)+2 by omega];grind

/-- Section 10. The signed class can have multiple exceptional tiles
in E. The construction in the reverse direction uses exactly one. -/
theorem criterion (hp : Poly.IsPrime p) (hq : Poly.IsPrime (p+2))
    (r : p=3*m+2) (l : 3≤m) :
    (SignedPerfect p m ↔ PairPerfect p m) ∧ (PairPerfect p m ↔ Join20.Squares m) := by
  have g := reverseDirection hp hq r l
  exact ⟨⟨fun h => g (toSquares l h),toSigned⟩,⟨fun h => toSquares l (toSigned h),g⟩⟩

theorem criterionP :
    (SignedPerfect 119989756886297 39996585628765 ↔ PairPerfect 119989756886297 39996585628765) ∧
    (PairPerfect 119989756886297 39996585628765 ↔ Join20.Squares 39996585628765) :=
  criterion studyPrimes.1 studyPrimes.2.1 (by decide) (by decide)

end Pinned19
