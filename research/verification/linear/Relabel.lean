import CycleRename
import RecordTransfer
import Branches

open Poly
open HalfNet hiding around
open Net45 Weave Dual69 Fan70 Polygon72 Search74 Turn73 System75
namespace Rename79
set_option maxHeartbeats 2200000

variable {k r j i : Nat} {s : Int} {π : List Nat} {ps ys : List Box}
variable {c : Graph} {f : V → Box} {vs : List V} {p : Box} {M : V → Word}
variable {B : MapWords}

/-- A witness may renumber the interior labels arbitrarily, shift
the origin on the outer cycle, and reorder faces and their starting darts.
No assumption about a symmetry of the unknown metric is needed. -/
theorem transport (g : Dissection s k ps) (m : Marking s k ps c f r ys vs M)
    (e : equivalent r k (vs.map M) B π=true) :
    ∃zs us N,Marking s k ps c f r zs us N ∧ us.map N=B := by
  simp only [equivalent,Bool.and_eq_true,List.all_eq_true,List.isPerm_iff] at e
  obtain ⟨⟨h,j0⟩,list⟩ := e
  have k0 := m.tiles.length_eq.symm.trans g.count
  have perm := permute h k0
  have np := (inputGrid (Join20.equalOfPerfect g)).1.nodup
  have nd := m.tiles.nodup_iff.mp np
  let N : V → Word := image π B ∘ M
  rw [List.map_map] at list
  obtain ⟨us,u,a⟩ := Transfer76.reorderMap list.symm
  have Fit (v) (i : v∈c.nodes) : fits π (M v) (N v)=true :=
    j0 _ (List.mem_map_of_mem (m.sites.subset i))
  have atP (p) (j : p∈ps) := reindex h k0 nd (m.tiles.subset j)
  have bd (p) (j : p∈ps) := sizePos k0 (m.tiles.subset j)
  have sides (v) (i : v∈c.nodes) (p) (j : p∈ps) (q) (n : q∈ps) :
      around (N v) (pos (order π ys) p) (pos (order π ys) q) ↔
        around (M v) (pos ys p) (pos ys q) := by
    rw [atP _ j,atP _ n]
    exact edgesSame h (Fit _ i) (m.regular _ i).2.2.2 (bd _ j) (bd _ n)
  refine ⟨_,_,N,⟨m.tiles.trans perm,m.sites.trans u.symm,m.count,?_,?_,?_,
    fun v i p j q n => (sides v i p j q n).trans (m.side _ i _ j _ n),
    fun v i p j q n => (sides v i p j q n).trans (m.reflected _ i _ j _ n),
    fun v i => regular h (Fit v i) (m.regular v i)⟩,a⟩
  · intro j bj c0
    obtain ⟨i,b,l⟩ := allNames h c0
    have u0 := (shiftLabel h b).1
    obtain ⟨p,m0,a0,y⟩ := m.order i (by omega) b
    exact ⟨p,m0,a0,by rw [atP _ m0,y,l]⟩
  · intro p j q n
    rw [atP _ j,atP _ n,m.onRim p j q n]
    exact (cyclic h m.count.2.2 (bd _ j) (bd _ n)).symm
  intro v i p j
  rw [atP _ j, happens h (Fit _ i) (m.regular _ i).2.2.2 (bd _ j)]
  exact m.occurs _ i _ j

theorem run (t : Floor69.Range k) (g : Dissection s k ps) (a : Complex s k ps c f)
    (m : Marking s k ps c f r ys vs M) (pin : Arc) :
    ∃X∈fast r k pin (vs.map M),Feasible s r k X := by
  obtain ⟨D0,x⟩ := chooseDirs a m
  have z := modelOf t g a m x
  obtain ⟨u,l,h,w⟩ := anyOrder z g pin
  have perm := List.reverse_perm vs
  rw [fastEq]
  exact ⟨_,w vs (.refl _),_,tables _ _ _ _ _,verified z g perm l h,
    fun _ b => readRows z g perm l h b⟩

open Batch79

def Represents (r k : Nat) (A : MapWords) (t : Disk) (π : List Nat) :=
  t.r==r && t.k==k && equivalent r k A (words t) π

theorem another (t : Floor69.Range k) (g : Dissection s k ps) (a : Complex s k ps c f)
    (m : Marking s k ps c f r ys vs M) {z : Disk} (b : Represents r k (vs.map M) z π=true) :
    ∃X∈entire z,Feasible s z.r z.k X := by
  simp only [Represents,Bool.and_eq_true,beq_iff_eq] at b
  obtain ⟨zs,us,N,h,e⟩ := transport g m b.2
  rw [entire,b.1.1,b.1.2,←e]
  exact run t g a h _

#print axioms transport
#print axioms another
end Rename79
