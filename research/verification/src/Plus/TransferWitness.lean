import Plus.TransferBoard
open Rect
namespace Transfer19
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def board24 := (Exact.board false).map (rect Exact.dimD)

/-- Study 07, the separate check of all 48 (positive) integer lengths.
It is enough for the transfer to check only the 24 horizontal ones. -/
theorem lengths24 :
    ((Exact.board false).map Exact.Rect.u ++ (Exact.board false).map Exact.Rect.v).Nodup := by
  decide +kernel

theorem fits24 :
    ∀ r∈Exact.board false, 0≤r.a ∧ 0≤r.b ∧ r.a+r.u≤Exact.dimD ∧ r.b+r.v≤Exact.dimD := by
  decide +kernel

theorem valid24 : ∀ r∈Exact.board false, (rect Exact.dimD r).ok := by
  intro r t
  have h := (Exact.boardOK false).1 r t
  exact normalizedValid (by decide) r (fits24 r t) ⟨h.1,h.2.1⟩

theorem covers24 : covers board24 := by
  apply normCover (by decide) valid24
  simpa only [Int.mul_one] using Exact.boardCover false 1 1 (by decide) (by decide)

theorem distinct24 : Different board24 :=
  normDiff (by decide) (by decide +kernel)

theorem rational24 : Template 24 board24 := by
  refine ⟨by decide,by rw [board24,List.length_map];decide +kernel,?_,?_,
    integration covers24,distinct24⟩
  · intro e m
    obtain ⟨r,t,rfl⟩ := List.mem_map.mp m
    exact valid24 r t
  intro e m
  obtain ⟨r,t,rfl⟩ := List.mem_map.mp m
  exact normArea (by decide) ((Exact.boardOK false).1 r t)

/-- The hypothesis in Study 19, section 11, is about different
    widths in one fixed orientation. It does not require incongruence
    under interchange of the two rectangle axes. -/
theorem instantiated :
    Join20.Squares 39996585628765 ∧ Border19.PairPerfect 119989756886297 39996585628765 :=
  transferP rational24.lower (by decide) rational24.size rational24.ok rational24.area
    covers24 rational24.diff

theorem pinned :
    Border19.SignedPerfect 119989756886297 39996585628765 ∧
    Border19.PairPerfect 119989756886297 39996585628765 :=
  ⟨Border19.toSigned instantiated.2,instantiated.2⟩

/-- Specialization of Study 20 D. The two families live at one
    common outer side. The perfect family has no remaining premise. -/
theorem families :
    ∃ s : Int, 0<s ∧
      Fit20.Many s 119989756886297 19998292814382 (Fit20.Twice 119989756886297) ∧
      Fit20.Many s 119989756886297 19998292814382 (Poly.Dissection s 119989756886297) := by
  obtain ⟨s,h,g,f⟩ := Fit20.theoremDP
  exact ⟨s,h,g,f instantiated.1⟩
/-- Expanded conclusion at a common side. Layout comparison permits
    the twelve symmetries of the outer hexagon and arbitrary reordering. -/
theorem perfectLayouts :
    ∃ s : Int, 0<s ∧ ∃ F : Fin 19998292814382 → List Poly.Box,
      (∀ i, Poly.Dissection s 119989756886297 (F i) ∧
        ∃ C D, Poly.Edge.exceptions (F i)=[C,D] ∧ Poly.sides C=5 ∧ Poly.sides D=5 ∧
          ∃ a : Two20.Axis, Cut20.parallel a C ∧ Cut20.parallel a D ∧
            Two20.imbalance s C=2/(119989756886297:Rat)) ∧
      ∀ i j, Poly.SameLayout (F i) (F j) → i=j := by
  obtain ⟨s,h,_,F,k,d⟩ := families
  exact ⟨s,h,F,fun i => ⟨(k i).2.2,(k i).2.1⟩,d⟩

end Transfer19
