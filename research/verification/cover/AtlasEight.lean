import Atlas84
import Atlas85
import Atlas86
import Atlas87
import Atlas88
import NodeFloor

open Poly Turn73 Search74 Net45 Dual69 Polygon72 Batch79 Rename79 Screening85 Slice91
namespace Atlas91
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

def disks8 := G84.disks ++ G85.disks ++ G86.disks ++ G87.disks ++ G88.disks

theorem sizeEight : disks8.length = 286 := by
  simp only [disks8,List.length_append,G84.size,G85.size,G86.size,G87.size,G88.size]

theorem coversEight : Tree88.CoversEight disks8 := by
  intro r a b
  by_cases u : r=4
  · subst r
    apply extend G84.covers
    intro z m
    simp only [disks8,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (m))))
  by_cases u : r=5
  · subst r
    apply extend G85.covers
    intro z m
    simp only [disks8,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr m)))
  by_cases u : r=6
  · subst r
    apply extend G86.covers
    intro z m
    simp only [disks8,List.mem_append]
    exact Or.inl (Or.inl (Or.inr m))
  by_cases u : r=7
  · subst r
    apply extend G87.covers
    intro z m
    simp only [disks8,List.mem_append]
    exact Or.inl (Or.inr m)
  by_cases u : r=8
  · subst r
    apply extend G88.covers
    intro z m
    simp only [disks8,List.mem_append]
    exact Or.inr m
  omega

theorem actualEight {s : Int} {ps : List Box} (g : Dissection s 8 ps) :
    ∃z∈disks8, Realizes s 8 ps z := by
  have j : Floor69.Range 8 := by unfold Floor69.Range;decide
  obtain ⟨c,f,r,ys,vs,M,a,m⟩ := Polygon72.disks j g
  have l : 5≤(vs.map M).length := by
    rw [List.length_map,←m.sites.length_eq]
    exact NodeFloor90.minimum j g a.input
  obtain ⟨z,w,π,t⟩ := coversEight _ m.count.2.1 m.count.2.2 _ (List.mem_filter.mpr
    ⟨survivesFilter j g a m,decide_eq_true l⟩)
  exact ⟨z,w,realized j g a (asMarking m) t⟩

theorem excludeEight (h : Small 8 disks8) : ¬Attainable 8 :=
  Tree88.reduce coversEight h

#print axioms sizeEight
#print axioms coversEight
#print axioms actualEight
#print axioms excludeEight
end Atlas91
