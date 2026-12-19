import Plus.CrownNet
open Std Lean.Grind LinearProof
namespace Perim08
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]

variable {v : Node} {s : Nat} {l : List Node}
def pivotList (l : List Node) := l.map Node.pivot

def leftOver : List Node → List Nat → List Nat
  | [],xs => xs
  | v::js,xs => leftOver js (xs.erase v.pivot)

theorem Echelon.tail (h : Echelon (v::l)) : Echelon l :=
  ⟨fun _ m => h.1 _ (List.mem_cons_of_mem _ m),(List.pairwise_cons.mp h.2).2⟩

theorem Echelon.gone (h : Echelon (v::l)) : v.pivot∉pivotList l := by
  intro m
  obtain ⟨w,k,e⟩ := List.mem_map.mp m
  exact (List.pairwise_cons.mp h.2).1 w k (by rw [←e];simp [Node.slots])

theorem remaining {xs : List Nat} (t : xs.Nodup) (h : Echelon l)
    (a : ∀v∈l, v.pivot∈xs) :
    (leftOver l xs).Nodup ∧
    (leftOver l xs).length+l.length=xs.length ∧
    (∀i, i∈leftOver l xs ↔ i∈xs ∧ i∉pivotList l) := by
  induction l generalizing xs with
  | nil => simp [leftOver,pivotList,t]
  | cons v l ih =>
    have j := a v (List.mem_cons_self)
    have q : ∀w∈l, w.pivot∈xs.erase v.pivot := by
      intro w k
      exact t.mem_erase_iff.mpr ⟨fun e => h.gone (List.mem_map.mpr ⟨w,k,e⟩),
        a w (List.mem_cons_of_mem _ k)⟩
    obtain ⟨r,u,z⟩ := ih (t.erase _) h.tail q
    have b := List.length_erase_of_mem j
    have p : 0<xs.length := List.length_pos_of_mem j
    rw [leftOver]
    refine ⟨r,by rw [List.length_cons];omega,?_⟩
    intro i;rw [z,t.mem_erase_iff]
    simp only [pivotList,List.map_cons,List.mem_cons];grind

def Diagram.free (g : Diagram) := leftOver g.ys g.slots

theorem Diagram.coordinates (g : Diagram) :
    g.free.Nodup ∧ g.free.length=g.tiles.length ∧
    (∀i, i∈g.free ↔ i∈g.slots ∧ i∉pivotList g.ys) := by
  have t : g.slots.Nodup := List.nodup_cons.mpr ⟨g.positive,g.once⟩
  obtain ⟨r,u,z⟩ := remaining t g.ordered
    (fun v h => List.mem_cons_of_mem _ (g.active v h _ (by simp [Node.slots])))
  have := g.count
  exact ⟨r,by unfold free;omega,z⟩

theorem Diagram.frameFree (g : Diagram) : 0∈g.free := by
  apply (g.coordinates.2.2 _).mpr
  refine ⟨List.mem_cons_self,?_⟩
  intro h
  obtain ⟨w,m,e⟩ := List.mem_map.mp h
  exact g.positive (g.active w m _ (by rw [←e];simp [Node.slots]))
end Perim08
