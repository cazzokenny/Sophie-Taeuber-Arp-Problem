import Atlas74
import Atlas75
import Atlas76
import Atlas77
import NodeFloor

open Poly Turn73 Search74 Net45 Dual69 Polygon72 Batch79 Rename79 Screening85 Slice91
namespace Atlas91
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

def disks7 := G74.disks ++ G75.disks ++ G76.disks ++ G77.disks

theorem sizeSeven : disks7.length = 25 := by
  simp only [disks7,List.length_append,G74.size,G75.size,G76.size,G77.size]

theorem coversSeven : Leaf89.CoversSeven disks7 := by
  intro r a b
  by_cases u : r=4
  · subst r
    apply extend G74.covers
    intro z m
    simp only [disks7,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (m)))
  by_cases u : r=5
  · subst r
    apply extend G75.covers
    intro z m
    simp only [disks7,List.mem_append]
    exact Or.inl (Or.inl (Or.inr m))
  by_cases u : r=6
  · subst r
    apply extend G76.covers
    intro z m
    simp only [disks7,List.mem_append]
    exact Or.inl (Or.inr m)
  by_cases u : r=7
  · subst r
    apply extend G77.covers
    intro z m
    simp only [disks7,List.mem_append]
    exact Or.inr m
  omega

theorem actualSeven {s : Int} {ps : List Box} (g : Dissection s 7 ps) :
    ∃z∈disks7, Realizes s 7 ps z := by
  have j : Floor69.Range 7 := by unfold Floor69.Range;decide
  obtain ⟨c,f,r,ys,vs,M,a,m⟩ := Polygon72.disks j g
  have l : 5≤(vs.map M).length := by
    rw [List.length_map,←m.sites.length_eq]
    exact NodeFloor90.minimum j g a.input
  obtain ⟨z,w,π,t⟩ := coversSeven _ m.count.2.1 m.count.2.2 _ (List.mem_filter.mpr
    ⟨survivesFilter j g a m,decide_eq_true l⟩)
  exact ⟨z,w,realized j g a (asMarking m) t⟩

theorem excludeSeven (h : Small 7 disks7) : ¬Attainable 7 :=
  Leaf89.reduce coversSeven h

#print axioms sizeSeven
#print axioms coversSeven
#print axioms actualSeven
#print axioms excludeSeven
end Atlas91
