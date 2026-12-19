import Filters
open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85
namespace Tree88
set_option maxRecDepth 32768
set_option maxHeartbeats 500000000
def disks : List Disk := [
 ⟨8,8,(0,5),[0, 5, 6, 7],[[0, 3, 4, 5], [0, 2, 3], [0, 1, 2]]⟩,
 ⟨8,8,(7,4),[7, 4, 5, 6],[[0, 3, 4, 7], [0, 2, 3], [0, 1, 2]]⟩,
 ⟨8,8,(6,3),[6, 3, 4, 5],[[0, 3, 6, 7], [0, 2, 3], [0, 1, 2]]⟩,
 ⟨8,8,(0,5),[0, 5, 6, 7],[[0, 4, 5], [0, 2, 3, 4], [0, 1, 2]]⟩,
 ⟨8,8,(0,1),[0, 1, 2],[[0, 2, 3, 4], [0, 4, 5, 6], [0, 6, 7]]⟩,
 ⟨8,8,(0,1),[0, 1, 2],[[0, 2, 3, 4], [0, 4, 5, 7], [7, 5, 6]]⟩,
 ⟨8,8,(0,1),[0, 1, 2],[[0, 2, 3, 4], [0, 4, 6, 7], [6, 4, 5]]⟩,
 ⟨8,8,(7,4),[7, 4, 5, 6],[[0, 4, 7], [0, 2, 3, 4], [0, 1, 2]]⟩,
 ⟨8,8,(0,5),[0, 5, 6, 7],[[0, 2, 3, 5], [0, 1, 2], [5, 3, 4]]⟩,
 ⟨8,8,(6,3),[6, 3, 4, 5],[[0, 2, 3, 6], [0, 1, 2], [0, 6, 7]]⟩,
 ⟨8,8,(7,4),[7, 4, 5, 6],[[7, 3, 4], [0, 2, 3, 7], [0, 1, 2]]⟩,
 ⟨8,8,(0,1),[0, 1, 2],[[0, 2, 3, 7], [7, 3, 4, 6], [6, 4, 5]]⟩,
 ⟨8,8,(5,2),[5, 2, 3, 4],[[0, 2, 5], [0, 5, 6, 7], [0, 1, 2]]⟩,
 ⟨8,8,(0,1),[0, 1, 2, 3],[[0, 3, 4], [0, 4, 5], [0, 5, 6, 7]]⟩,
 ⟨8,8,(0,1),[0, 1, 2, 3],[[0, 3, 4], [0, 4, 7], [7, 4, 5, 6]]⟩,
 ⟨8,8,(1,2),[1, 2, 3, 0],[[3, 4, 5, 0], [5, 6, 0], [6, 7, 0]]⟩,
 ⟨8,8,(2,3),[2, 3, 4, 1],[[1, 4, 5, 0], [5, 6, 0], [6, 7, 0]]⟩,
 ⟨8,8,(3,4),[3, 4, 5, 2],[[1, 2, 5, 0], [5, 6, 0], [6, 7, 0]]⟩,
 ⟨8,8,(1,2),[1, 2, 3, 0],[[3, 4, 0], [4, 5, 6, 0], [6, 7, 0]]⟩,
 ⟨8,8,(6,7),[6, 7, 0],[[4, 5, 6, 0], [1, 3, 4, 0], [2, 3, 1]]⟩,
 ⟨8,8,(6,7),[6, 7, 0],[[4, 5, 6, 0], [1, 2, 4, 0], [3, 4, 2]]⟩,
 ⟨8,8,(2,3),[2, 3, 4, 1],[[1, 4, 0], [4, 5, 6, 0], [6, 7, 0]]⟩,
 ⟨8,8,(3,4),[3, 4, 5, 2],[[2, 5, 6, 0], [6, 7, 0], [1, 2, 0]]⟩,
 ⟨8,8,(2,3),[2, 3, 4, 1],[[4, 5, 1], [1, 5, 6, 0], [6, 7, 0]]⟩,
 ⟨8,8,(5,6),[5, 6, 7, 0],[[4, 5, 0], [1, 4, 0], [2, 3, 4, 1]]⟩]
def four (a : MapWords) := decide (a.length=4) && useDisk 8 8 a
def grid := (gen 6 8 0).filter (fun F => enough 8 8 (F.map labels))
def select (l : List Faces) := (l.flatMap (coarsen 8 8)).filter four

def sub (i : Nat) := select ((grid.drop (6*i)).take 6)
theorem size : grid.length=132 := by decide +kernel

theorem allGroups (h : ∀j,j<22 → CoveredList 8 8 disks (sub j)) :
    CoveredList 8 8 disks ((candidates 8 8).filter four) := by
  intro A m
  obtain ⟨m,t⟩ := List.mem_filter.mp m
  change A∈grid.flatMap (coarsen 8 8) at m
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

end Tree88
