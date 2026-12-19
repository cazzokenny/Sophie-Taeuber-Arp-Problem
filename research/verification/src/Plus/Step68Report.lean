import Plus.Step68Deficit
import Plus.Step68Sharp
import Plus.Step68AllRecords
namespace Grid68
open Mondrian Count68
set_option maxHeartbeats 1400000

theorem allLayouts : ∀ r∈census, Outcomes r := verified allRecords

theorem projectionCensus :
    census.length=4376 ∧
    ((census.filter (fun r => unaligned (data r))).map (fun r => (r.n,widths (data r))))=
      [(20,10),(20,10),(22,18)] := by
  have rewriteTable (l : List Record) (h : ∀ r∈l, Outcomes r) :
      ((l.filter (fun r => unaligned (data r))).map (fun r => (r.n,widths (data r))))=
      survivors l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.forall_mem_cons] at h
      have w := h.1.2.1
      have v := h.1.2.2.1
      have f := ih h.2
      unfold survivors at *
      rw [List.filter_cons,List.filter_cons,v]
      split <;> simp only [List.map_cons,w,f]
  rw [rewriteTable census allLayouts]
  exact ⟨allRecords.1,allRecords.2.2⟩

theorem repeated (r : Record) (m : r∈census) :
    ¬((data r).map width).Nodup ∧ ¬((data r).map height).Nodup := by
  obtain ⟨t,_,_,z,_⟩ := allLayouts r m
  rw [←iffLen,←iffLen,←nwidths,←equalCounts t,List.length_map,List.length_map,t.size]
  exact ⟨by omega,by omega⟩

theorem listed (r : Record) (m : r∈census) :
    Tiling (den r.n) r.n (data r) ∧ Accept (data r) :=
  ⟨(allLayouts r m).1,tableBound allRecords m⟩

theorem upper {l : List Rect} (p : Reduces census l) :
    widths l<l.length ∧ (unaligned l=true →
      20≤l.length ∧ (l.length≤21 → widths l+10≤l.length) ∧ widths l+4≤l.length) := by
  obtain ⟨h,f⟩ := reduceBound allRecords p
  unfold deficit freeBound at *
  refine ⟨by omega,?_⟩
  intro a;obtain ⟨e,g⟩ := f a;split at g <;> omega
end Grid68
