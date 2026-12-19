import Plus.Work69Zones
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Floor69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

/-- The two reflections acting directly on elementary cells. The −1
comes from the half-open integer cell indices. -/
def sideCell (t : Cell) : Cell :=
  ⟨-t.z-1,t.y,-t.x-1,by have := t.low;omega,by have := t.high;omega⟩
def barCell (t : Cell) : Cell :=
  ⟨t.z,-t.y-1,t.x,by have := t.high;omega,by have := t.low;omega⟩
def bar (p : Box) : Box := invert (M 0 p)
theorem barAction : Few.Action bar := act (f:=M 0) (h:=invert) (actionM 0) invertAction

theorem reflectedEnds (l : Exact s (hZ v w) 0 p) (r : Exact s (hZ v w) 1 q)
    (h : toward v E w) (a : p.ok) (b : q.ok) :
    Under p (M 0 q) ∨ Under (M 0 q) p := by
  have left (t : Cell) : p.has t ↔ (hex s).has t ∧ t.x<v.x ∧ t.z<v.z := by
    rw [l t];simp only [hZ];grind
  have right (t : Cell) : (M 0 q).has t ↔
      (hex s).has t ∧ t.x< -w.z ∧ t.z< -w.x := by
    rw [show (M 0 q).has t ↔ q.has (sideCell t) by simp only [M,Box.has,sideCell];omega,r]
    simp only [Box.has,hex,sideCell,hZ,V.z,toward] at h ⊢;grind
  by_cases f : v.x≤ -w.z
  · left
    apply Junction.coordinates a
    intro t m
    rw [right];rw [left] at m
    obtain ⟨g,i,j⟩ := m
    simp only [toward,V.z] at h i j f ⊢
    exact ⟨g,by omega,by omega⟩
  right
  apply Junction.coordinates ((actionM 0).ok _ b)
  intro t m
  rw [left];rw [right] at m
  obtain ⟨g,i,j⟩ := m
  simp only [toward,V.z] at h i j f ⊢
  exact ⟨g,by omega,by omega⟩

end Floor69
