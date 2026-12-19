import Filters
open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85
namespace Leaf89
set_option maxRecDepth 32768
set_option maxHeartbeats 500000000
def disks : List Disk := [
 ⟨7,7,(0,4),[0, 4, 5, 6],[[0, 3, 4], [0, 2, 3], [0, 1, 2]]⟩,
 ⟨7,7,(0,1),[0, 1, 2],[[0, 2, 3], [0, 3, 4, 5], [0, 5, 6]]⟩,
 ⟨7,7,(0,1),[0, 1, 2],[[0, 2, 3], [0, 3, 4, 6], [6, 4, 5]]⟩,
 ⟨7,7,(0,1),[0, 1, 2],[[0, 2, 3], [0, 3, 5, 6], [5, 3, 4]]⟩,
 ⟨7,7,(6,3),[6, 3, 4, 5],[[0, 3, 6], [0, 2, 3], [0, 1, 2]]⟩,
 ⟨7,7,(0,1),[0, 1, 2],[[0, 2, 3, 5], [5, 3, 4], [0, 5, 6]]⟩,
 ⟨7,7,(0,4),[0, 4, 5, 6],[[0, 2, 4], [0, 1, 2], [4, 2, 3]]⟩,
 ⟨7,7,(1,2),[1, 2, 3, 0],[[3, 4, 0], [4, 5, 0], [5, 6, 0]]⟩,
 ⟨7,7,(5,6),[5, 6, 0],[[4, 5, 0], [2, 3, 4, 0], [1, 2, 0]]⟩,
 ⟨7,7,(5,6),[5, 6, 0],[[4, 5, 0], [1, 3, 4, 0], [2, 3, 1]]⟩,
 ⟨7,7,(5,6),[5, 6, 0],[[4, 5, 0], [1, 2, 4, 0], [3, 4, 2]]⟩,
 ⟨7,7,(2,3),[2, 3, 4, 1],[[1, 4, 0], [4, 5, 0], [5, 6, 0]]⟩]
def four (a : MapWords) := decide (a.length=4) && useDisk 7 7 a
def grid := (gen 5 7 0).filter (fun F => enough 7 7 (F.map labels))
def select (l : List Faces) := (l.flatMap (coarsen 7 7)).filter four

def sub (i : Nat) := select ((grid.drop (6*i)).take 6)
theorem size : grid.length=42 := by decide +kernel

theorem allGroups (h : ∀j,j<7 → CoveredList 7 7 disks (sub j)) :
    CoveredList 7 7 disks ((candidates 7 7).filter four) := by
  intro A m
  obtain ⟨m,t⟩ := List.mem_filter.mp m
  change A∈grid.flatMap (coarsen 7 7) at m
  obtain ⟨F,i,q⟩ := List.mem_flatMap.mp m
  obtain ⟨u,l,v⟩ := List.mem_iff_getElem.mp i
  rw [size] at l
  apply h (u/6) (by omega) A
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨F,?_,q⟩,t⟩
  apply List.mem_iff_getElem?.mpr
  refine ⟨u%6,?_⟩
  rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,
    show 6*(u/6)+u%6=u by omega,List.getElem?_eq_getElem (by rw [size];omega),v]

end Leaf89
