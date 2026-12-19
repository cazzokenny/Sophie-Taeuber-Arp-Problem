import Filters
open Screen.Disk Disk71 Polygon72 Rename79 Batch79 Screening85
namespace Slice91
set_option maxHeartbeats 2000000

def grid (r k : Nat) := (gen (r+2*(k-r)-2) r (k-r)).filter fun F => enough r k (F.map labels)
def part (r k : Nat) (L : List Faces) :=
  ((L.flatMap (coarsen r k)).filter (useDisk r k)).filter (fun A => decide (5≤A.length))
def active (r k : Nat) := part r k (grid r k)
def Good (r k : Nat) (D : List Disk) (L : List Faces) := CoveredList r k D (part r k L)

variable {r k : Nat} {D E : List Disk} {L M : List Faces}

theorem extend {U : List MapWords} (h : CoveredList r k D U) (w : D ⊆ E) :
    CoveredList r k E U := by
  intro A i
  obtain ⟨z,m,π,v⟩ := h _ i
  exact ⟨z,w m,π,v⟩

theorem combine (p : Good r k D L) (q : Good r k D M) : Good r k D (L++M) := by
  intro A i
  simp only [part,List.flatMap_append,List.filter_append,List.mem_append] at i
  rcases i with h|h
  · exact p A h
  exact q A h

theorem source (a : grid r k=L) (b : Good r k D L) : CoveredList r k D (active r k) := by
  unfold active
  rw [a]
  exact b

theorem chunk {t : List Link} (h : checkList r k D (part r k L) t=true) :
    Good r k D L := checkSound h

theorem nineEq (r : Nat) : active r 9 = reduced r 9 := by
  change (reduced r 9).filter _ = _
  apply List.filter_eq_self.mpr
  intro A i
  have f := (List.mem_filter.mp i).2
  simp only [useDisk,decide_eq_true_eq] at f
  have m := f.2.1
  have n := f.2.2.1
  exact decide_eq_true (by omega)

#print axioms nineEq
end Slice91
